module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03161.BesselIntegral

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral

/-!
# Series--Integral Definitions ($F_2, F_3, F_4$), Pochhammer Ratios, and Theorem 2 ($F_2$)

This module defines the generalized series-integrals $F_2$, $F_3$, and $F_4$, proves the rising
Pochhammer telescoping and right-half-plane power identity, establishes the Fubini--Tonelli
interchange and Fox--Wright evaluation of $F_2$ (`besselFoxWrightIntegral2_eq_foxWright_of_one_lt`,
`besselFoxWrightIntegral2_eq_foxWright_one`), and provides divergence counterexamples outside the
convergence regime from Sections 1 and 3 of S. A. Dar, M. Kamarujjama, and R. B. Paris,
`arXiv:2205.03161v1`.

## Main declarations

* `besselFoxWrightIntegral2`, `realBesselFoxWrightIntegral2`, `besselFoxWrightIntegral3`,
  `realBesselFoxWrightIntegral3`, `besselFoxWrightIntegral4`, `realBesselFoxWrightIntegral4`,
  `besselFoxWrightIntegral3_ones_eq_besselFoxWrightIntegral4`: definitions and basic bridges.
* `ascPochhammer_eval_mul_add_eq`, `ascPochhammer_div_one_add_eq`,
  `cpow_pochhammer_ratio_div_cpow_eq`: Pochhammer telescoping and power identity.
* `besselFoxWrightIntegral2_eq_tsum_cpow_of_one_lt`, `besselFoxWrightIntegral2_eq_tsum_cpow_one`,
  `besselFoxWrightIntegral2_eq_tsum_pochhammer_of_one_lt`,
  `besselFoxWrightIntegral2_eq_tsum_pochhammer_one`,
  `besselFoxWrightIntegral2_eq_foxWright_of_one_lt`, `besselFoxWrightIntegral2_eq_foxWright_one`,
  `realBesselFoxWrightIntegral2_eq_foxWright_of_one_lt`,
  `realBesselFoxWrightIntegral2_eq_foxWright_one`: weighted series-integral evaluations of $F_2$.
* `counterexample_besselFoxWrightIntegral2_neg_c`,
  `counterexample_besselFoxWrightIntegral2_subcritical`: sharpness counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Sections 1 and 3):
  `(1.11)`--`(1.13)` (lines 128--138); `(3.1)` (lines 183--194).

## Formalization Notes

* `arXiv:2205.03161v1`, Section 3, `(3.1)` (lines 183--189): stated under $\xi > 0$ and
  $\mathrm{Re}(b) > 0$ for bounded $\Theta$, the evaluation requires $\mathrm{Re}(c) \ge 0$
  (`counterexample_besselFoxWrightIntegral2_neg_c`) and splits into $\xi > 1$ (valid for all
  $y > 0$) versus $\xi = 1$ (valid on $0 < y < \mathrm{Re}(b)$), diverging for $0 < \xi < 1$
  (`counterexample_besselFoxWrightIntegral2_subcritical`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 1: Generalized Series--Integrals $F_2$, $F_3$, and $F_4$ -/

section DefinitionsF2F3F4

/-- Second generalized Bessel series-integral
$F_2(\mu, \xi, b, c, \nu, y) = \sum_{k=0}^\infty \frac{\Theta(k)}{k!} \int_0^\infty x^\mu
e^{-(b + k c) x^\xi} \sqrt{x y}\,J_\nu(x y)\,dx$. -/
def besselFoxWrightIntegral2 (Θ : ℕ → ℂ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) : ℂ :=
  ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ *
    Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) * (Real.sqrt (x * y) : ℂ) *
    Complex.besselJ ν ((x * y : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.besselFoxWrightIntegral2`. -/
theorem besselFoxWrightIntegral2_def (Θ : ℕ → ℂ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ *
        Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) * (Real.sqrt (x * y) : ℂ) *
        Complex.besselJ ν ((x * y : ℝ) : ℂ) := by rfl

/-- Representation of `besselFoxWrightIntegral2` as a weighted series of `besselFoxWrightIntegral1`
evaluations at shifted exponential parameters $b + k c$. -/
@[grind =] theorem besselFoxWrightIntegral2_eq_tsum_besselFoxWrightIntegral1
    (Θ : ℕ → ℂ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
        besselFoxWrightIntegral1 μ ξ (b + (k : ℂ) * c) ν y := by
  simp_rw [besselFoxWrightIntegral2_def, besselFoxWrightIntegral1_def]

@[simp, grind =] theorem besselFoxWrightIntegral2_zero_right
    (Θ : ℕ → ℂ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) :
    besselFoxWrightIntegral2 Θ μ ξ b c ν 0 = 0 := by
  simp [besselFoxWrightIntegral2_eq_tsum_besselFoxWrightIntegral1]

/-- Real-valued generalized Bessel series-integral $F_2(\mu, \xi, b, c, \nu, y)$. -/
def realBesselFoxWrightIntegral2 (Θ : ℕ → ℝ) (μ ξ b c ν y : ℝ) : ℝ :=
  ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) * ∫ x in Set.Ioi (0 : ℝ),
    x ^ μ * Real.exp (-(b + (k : ℝ) * c) * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realBesselFoxWrightIntegral2`. -/
theorem realBesselFoxWrightIntegral2_def (Θ : ℕ → ℝ) (μ ξ b c ν y : ℝ) :
    realBesselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ μ * Real.exp (-(b + (k : ℝ) * c) * x ^ ξ) *
          Real.sqrt (x * y) * Real.besselJ ν (x * y) := by rfl

/-- Representation of `realBesselFoxWrightIntegral2` as a weighted series of
`realBesselFoxWrightIntegral1` evaluations at $b + k c$. -/
@[grind =] theorem realBesselFoxWrightIntegral2_eq_tsum_realBesselFoxWrightIntegral1
    (Θ : ℕ → ℝ) (μ ξ b c ν y : ℝ) :
    realBesselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
        realBesselFoxWrightIntegral1 μ ξ (b + (k : ℝ) * c) ν y := by
  simp_rw [realBesselFoxWrightIntegral2_def, realBesselFoxWrightIntegral1_def]

@[simp, grind =] theorem realBesselFoxWrightIntegral2_zero_right (Θ : ℕ → ℝ) (μ ξ b c ν : ℝ) :
    realBesselFoxWrightIntegral2 Θ μ ξ b c ν 0 = 0 := by
  simp [realBesselFoxWrightIntegral2_eq_tsum_realBesselFoxWrightIntegral1]

/-- Coercion compatibility between `realBesselFoxWrightIntegral2` and `besselFoxWrightIntegral2`
for $y \ge 0$. -/
@[simp, grind =] theorem ofReal_realBesselFoxWrightIntegral2
    (Θ : ℕ → ℝ) (μ ξ b c ν : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (realBesselFoxWrightIntegral2 Θ μ ξ b c ν y : ℂ) =
      besselFoxWrightIntegral2 (fun k ↦ (Θ k : ℂ)) (μ : ℂ) ξ (b : ℂ) (c : ℂ) (ν : ℂ) y := by
  rw [realBesselFoxWrightIntegral2_eq_tsum_realBesselFoxWrightIntegral1,
    besselFoxWrightIntegral2_eq_tsum_besselFoxWrightIntegral1, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    ofReal_realBesselFoxWrightIntegral1 μ ξ (b + (k : ℝ) * c) ν hy]
  push_cast; rfl

/-- Third generalized Bessel definite integral
$F_3(\mu, \xi, b, c, \nu, y) = \int_0^\infty x^\mu e^{-b x^\xi}
{}_r\Psi_s[(\alpha_i, A_i); (\beta_j, B_j) \mid e^{-c x^\xi}] \sqrt{x y}\,J_\nu(x y)\,dx$. -/
def besselFoxWrightIntegral3 {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
    Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
    (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.besselFoxWrightIntegral3`. -/
theorem besselFoxWrightIntegral3_def {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral3 α A β B μ ξ b c ν y =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
        Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem besselFoxWrightIntegral3_zero_right {r s : ℕ} (α : Fin r → ℂ)
    (A : Fin r → ℝ) (β : Fin s → ℂ) (B : Fin s → ℝ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) :
    besselFoxWrightIntegral3 α A β B μ ξ b c ν 0 = 0 := by simp [besselFoxWrightIntegral3_def]

/-- Real-valued generalized Fox--Wright Bessel definite integral $F_3(\mu, \xi, b, c, \nu, y)$. -/
def realBesselFoxWrightIntegral3 {r s : ℕ} (α : Fin r → ℝ) (A : Fin r → ℝ)
    (β : Fin s → ℝ) (B : Fin s → ℝ) (μ ξ b c ν y : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-b * x ^ ξ) *
    Real.genWright r s α A β B (Real.exp (-c * x ^ ξ)) * Real.sqrt (x * y) * Real.besselJ ν (x * y)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realBesselFoxWrightIntegral3`. -/
theorem realBesselFoxWrightIntegral3_def {r s : ℕ} (α : Fin r → ℝ) (A : Fin r → ℝ)
    (β : Fin s → ℝ) (B : Fin s → ℝ) (μ ξ b c ν y : ℝ) :
    realBesselFoxWrightIntegral3 α A β B μ ξ b c ν y =
      ∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-b * x ^ ξ) *
        Real.genWright r s α A β B (Real.exp (-c * x ^ ξ)) *
        Real.sqrt (x * y) * Real.besselJ ν (x * y) := by rfl

@[simp, grind =] theorem realBesselFoxWrightIntegral3_zero_right {r s : ℕ} (α : Fin r → ℝ)
    (A : Fin r → ℝ) (β : Fin s → ℝ) (B : Fin s → ℝ) (μ ξ b c ν : ℝ) :
    realBesselFoxWrightIntegral3 α A β B μ ξ b c ν 0 = 0 := by
  simp [realBesselFoxWrightIntegral3_def]

/-- Coercion compatibility between `realBesselFoxWrightIntegral3` and `besselFoxWrightIntegral3`
for $y \ge 0$. -/
@[simp, grind =] theorem ofReal_realBesselFoxWrightIntegral3 {r s : ℕ} (α : Fin r → ℝ)
    (A : Fin r → ℝ) (β : Fin s → ℝ) (B : Fin s → ℝ) (μ ξ b c ν : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (realBesselFoxWrightIntegral3 α A β B μ ξ b c ν y : ℂ) =
      besselFoxWrightIntegral3 (fun i ↦ (α i : ℂ)) A (fun j ↦ (β j : ℂ)) B
        (μ : ℂ) ξ (b : ℂ) (c : ℂ) (ν : ℂ) y := by
  rw [realBesselFoxWrightIntegral3_def, besselFoxWrightIntegral3_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cpow hx.le, Complex.ofReal_genWright r s, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_cpow hx.le,
    Real.ofReal_besselJ_of_nonneg ν (mul_nonneg hx.le hy)]

/-- Fourth generalized Bessel definite integral
$F_4(\mu, \xi, b, c, \nu, y) = \int_0^\infty x^\mu e^{-b x^\xi}
{}_r F_s(\alpha_1, \ldots, \alpha_r; \beta_1, \ldots, \beta_s; e^{-c x^\xi})
\sqrt{x y}\,J_\nu(x y)\,dx$. -/
def besselFoxWrightIntegral4 {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
    Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
    (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.besselFoxWrightIntegral4`. -/
theorem besselFoxWrightIntegral4_def {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral4 α β μ ξ b c ν y =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
        Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem besselFoxWrightIntegral4_zero_right {r s : ℕ} (α : Fin r → ℂ)
    (β : Fin s → ℂ) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) :
    besselFoxWrightIntegral4 α β μ ξ b c ν 0 = 0 := by simp [besselFoxWrightIntegral4_def]

/-- Real-valued generalized hypergeometric Bessel integral $F_4(\mu, \xi, b, c, \nu, y)$. -/
def realBesselFoxWrightIntegral4 {r s : ℕ} (α : Fin r → ℝ) (β : Fin s → ℝ)
    (μ ξ b c ν y : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-b * x ^ ξ) *
    (Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
      (Real.exp (-c * x ^ ξ) : ℂ)).re * Real.sqrt (x * y) * Real.besselJ ν (x * y)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realBesselFoxWrightIntegral4`. -/
theorem realBesselFoxWrightIntegral4_def {r s : ℕ} (α : Fin r → ℝ) (β : Fin s → ℝ)
    (μ ξ b c ν y : ℝ) :
    realBesselFoxWrightIntegral4 α β μ ξ b c ν y =
      ∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-b * x ^ ξ) *
        (Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
          (Real.exp (-c * x ^ ξ) : ℂ)).re * Real.sqrt (x * y) * Real.besselJ ν (x * y) := by rfl

@[simp, grind =] theorem realBesselFoxWrightIntegral4_zero_right {r s : ℕ} (α : Fin r → ℝ)
    (β : Fin s → ℝ) (μ ξ b c ν : ℝ) :
    realBesselFoxWrightIntegral4 α β μ ξ b c ν 0 = 0 := by
  simp [realBesselFoxWrightIntegral4_def]

private lemma ofReal_re_generalized {r s : ℕ} (α : Fin r → ℝ) (β : Fin s → ℝ) (w : ℝ) :
    (((Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) (w : ℂ)).re : ℝ) : ℂ) =
      Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) (w : ℂ) := by
  have hconj : conj (Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) (w : ℂ)) =
      Hypergeometric.generalized (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) (w : ℂ) := by
    simp_rw [Hypergeometric.generalized_def, Complex.conj_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.map_generalizedCoeff (starRingEnd ℂ), Complex.conj_ofReal]
    congr 1 <;> funext idx <;> simp
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm

/-- Coercion compatibility between `realBesselFoxWrightIntegral4` and `besselFoxWrightIntegral4`
for $y \ge 0$. -/
@[simp, grind =] theorem ofReal_realBesselFoxWrightIntegral4 {r s : ℕ} (α : Fin r → ℝ)
    (β : Fin s → ℝ) (μ ξ b c ν : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (realBesselFoxWrightIntegral4 α β μ ξ b c ν y : ℂ) =
      besselFoxWrightIntegral4 (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
        (μ : ℂ) ξ (b : ℂ) (c : ℂ) (ν : ℂ) y := by
  rw [realBesselFoxWrightIntegral4_def, besselFoxWrightIntegral4_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cpow hx.le, ofReal_re_generalized, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_cpow hx.le,
    Real.ofReal_besselJ_of_nonneg ν (mul_nonneg hx.le hy)]

/-- Unit-step bridge reducing `besselFoxWrightIntegral3` at $A \equiv 1, B \equiv 1$ to a Gamma
ratio times `besselFoxWrightIntegral4` away from nonpositive integer poles. -/
theorem besselFoxWrightIntegral3_ones_eq_besselFoxWrightIntegral4 {r s : ℕ}
    {α : Fin r → ℂ} {β : Fin s → ℂ} (hα : ∀ i (m : ℕ), α i ≠ -(m : ℂ))
    (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) (μ : ℂ) (ξ : ℝ) (b c ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral3 α (fun _ ↦ 1) β (fun _ ↦ 1) μ ξ b c ν y =
      ((∏ i, Complex.Gamma (α i)) / (∏ j, Complex.Gamma (β j))) *
        besselFoxWrightIntegral4 α β μ ξ b c ν y := by
  rw [besselFoxWrightIntegral3_def, besselFoxWrightIntegral4_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [Complex.genWright_ones_eq_generalized hα hβ]; ring

end DefinitionsF2F3F4

/-! ### Part 2: Pochhammer Telescoping and Branch-Free Power Identity -/

section PochhammerRatio

/-- Rising-Pochhammer shift identity $(w)_k (w + k) = w (1 + w)_k$ over $\mathbb{C}$. -/
theorem ascPochhammer_eval_mul_add_eq (w : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval w * (w + (k : ℂ)) = w * (ascPochhammer ℂ k).eval (1 + w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      ih, show (1 + w + (k : ℂ)) = w + (k : ℂ) + 1 by ring]; ring

/-- Telescoped ratio $(b / c)_k / (1 + b / c)_k = b / (b + k c)$ whenever $b \ne 0$, $c \ne 0$, and
$b + j c \ne 0$ for $1 \le j \le k$. -/
theorem ascPochhammer_div_one_add_eq {b c : ℂ} {k : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : ∀ j : ℕ, 1 ≤ j → j ≤ k → b + (j : ℂ) * c ≠ 0) :
    (ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c) =
      b / (b + (k : ℂ) * c) := by
  have hden : (ascPochhammer ℂ k).eval (1 + b / c) ≠ 0 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero (ih fun j hj1 hjm ↦ hbc j hj1 (Nat.le_succ_of_le hjm)) ?_
      have hm1 : b + ((m + 1 : ℕ) : ℂ) * c ≠ 0 := hbc (m + 1) (by omega) le_rfl
      intro h0
      apply hm1
      have hmul := congrArg (· * c) h0
      rw [zero_mul] at hmul
      rw [show b + ((m + 1 : ℕ) : ℂ) * c = (1 + b / c + (m : ℂ)) * c by
        push_cast; field_simp [hc]; ring]
      exact hmul
  have hbk : b + (k : ℂ) * c ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hb
    · exact hbc k hk le_rfl
  rw [div_eq_div_iff hden hbk]
  have htel := congrArg (· * c) (ascPochhammer_eval_mul_add_eq (b / c) k)
  calc (ascPochhammer ℂ k).eval (b / c) * (b + (k : ℂ) * c)
      = (ascPochhammer ℂ k).eval (b / c) * (b / c + (k : ℂ)) * c := by field_simp [hc]
    _ = b / c * (ascPochhammer ℂ k).eval (1 + b / c) * c := htel
    _ = b * (ascPochhammer ℂ k).eval (1 + b / c) := by field_simp [hc]

/-- Branch-free complex power identity: for $\mathrm{Re}(b) > 0$, $c \ne 0$, $\mathrm{Re}(c) \ge 0$,
and $\sigma \in \mathbb{C}$, $\bigl((b / c)_k / (1 + b / c)_k\bigr)^\sigma / b^\sigma =
(b + k c)^{-\sigma}$. -/
theorem cpow_pochhammer_ratio_div_cpow_eq {b c : ℂ} (hb : 0 < b.re) (hc0 : c ≠ 0)
    (hc : 0 ≤ c.re) (σ : ℂ) (k : ℕ) :
    (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) / b ^ σ =
      (b + (k : ℂ) * c) ^ (-σ) := by
  have hre_pos : ∀ j : ℕ, 0 < (b + (j : ℂ) * c).re := fun j ↦ by
    have : (b + (j : ℂ) * c).re = b.re + (j : ℝ) * c.re := by simp
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hc]
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hd_pos : 0 < (b + (k : ℂ) * c).re := hre_pos k
  let d : ℂ := b + (k : ℂ) * c
  have hd_ne : d ≠ 0 := fun h ↦ by simp [d, h] at hd_pos
  have hbc : ∀ j : ℕ, 1 ≤ j → j ≤ k → b + (j : ℂ) * c ≠ 0 := fun j _ _ h ↦ by
    have h0 : (b + (j : ℂ) * c).re = 0 := by rw [h]; rfl
    linarith [hre_pos j]
  rw [ascPochhammer_div_one_add_eq hb_ne hc0 hbc]
  change ((b / d) ^ σ) / b ^ σ = d ^ (-σ)
  have harg_b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have harg_d := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hd_pos))
  have hd_arg_ne : d.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have hlog : Complex.log (b / d) = Complex.log b - Complex.log d := by
    rw [div_eq_mul_inv, Complex.log_mul hb_ne (inv_ne_zero hd_ne) (by
      rw [Complex.arg_inv]; simp only [hd_arg_ne, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩), Complex.log_inv d hd_arg_ne, sub_eq_add_neg]
  have hbs_ne : b ^ σ ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hb_ne]; exact Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hb_ne hd_ne), hlog, sub_mul, Complex.exp_sub,
    ← Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hd_ne (-σ), mul_neg,
    Complex.exp_neg]
  field_simp [hbs_ne, Complex.exp_ne_zero (Complex.log d * σ)]

end PochhammerRatio

/-! ### Part 3: Master Weighted Series--Integral & Fubini Engine and Evaluation of $F_2$ -/

section SeriesIntegralF2

private lemma cpow_ne_zero_of_ne_zero' {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma real_integral_rpow_mul_exp_neg_rpow {α s r : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x ^ α) =
      α⁻¹ * Real.Gamma (s / α) * r ^ (-s / α) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, show (∫ x in Set.Ioi (0 : ℝ),
      ((x ^ (s - 1) * Real.exp (-r * x ^ α) : ℝ) : ℂ)) = ∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((x : ℂ) ^ (α : ℂ)) * (r : ℂ)) from
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cpow hx.le]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring,
    Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi hα (by simpa using hs) (by simpa using hr),
    show (s : ℂ) / (α : ℂ) = ((s / α : ℝ) : ℂ) by push_cast; rfl,
    show -(s : ℂ) / (α : ℂ) = ((-s / α : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← Complex.ofReal_cpow hr.le]; push_cast; rfl

private lemma integral_norm_besselIntegrand_le {μ b a ν : ℂ} {ξ y : ℝ}
    (hξ : 0 < ξ) (hb : 0 < b.re) (hba : b.re ≤ a.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hsum0 : Summable fun ℓ : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖)
    (hint_g : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ))) :
    ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)‖ ≤
      ((‖((y / 2 : ℝ) : ℂ) ^ ν‖ * Real.sqrt y / ξ) *
        ∑' ℓ : ℕ, ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ]
          ![ν + 1] ![1] ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖) /
        a.re ^ (foxWrightSigma μ ξ ν).re := by
  have ha : 0 < a.re := hb.trans_le hba
  let σR : ℝ := (foxWrightSigma μ ξ ν).re
  let K : ℝ := ‖((y / 2 : ℝ) : ℂ) ^ ν‖ * Real.sqrt y
  let c : ℕ → ℝ := fun ℓ ↦
    K * ((y ^ 2 / 4) ^ ℓ / ((ℓ.factorial : ℝ) * ‖Complex.Gamma (ν + 1 + (ℓ : ℂ))‖))
  let B : ℕ → ℝ → ℝ := fun ℓ x ↦
    c ℓ * (x ^ (μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ) - 1) * Real.exp (-a.re * x ^ ξ))
  have hs_pos (ℓ : ℕ) : 0 < μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ) := by
    rw [Complex.add_re] at hμν; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hB_int (ℓ : ℕ) : Integrable (B ℓ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [hs_pos ℓ]) hξ ha).const_mul (c ℓ)
  have hB_nn (ℓ : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ B ℓ x := by dsimp only [B, c, K]; positivity
  have hB_val (ℓ : ℕ) : ∫ x in Set.Ioi (0 : ℝ), B ℓ x ≤
      ((K / ξ) / a.re ^ σR) * ‖Complex.genWrightTerm ![(σR : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖ := by
    dsimp only [B]
    rw [integral_const_mul, real_integral_rpow_mul_exp_neg_rpow hξ (hs_pos ℓ) ha]
    have hdiv : (μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ)) / ξ = σR + (ℓ : ℝ) * (2 / ξ) := by
      dsimp [σR]; rw [foxWrightSigma_re]; field_simp [hξ.ne']
    have hrpow_le : a.re ^ (-(σR + (ℓ : ℝ) * (2 / ξ))) ≤
        (a.re ^ σR)⁻¹ * (b.re ^ (2 / ξ))⁻¹ ^ ℓ := by
      rw [neg_add, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_neg ha.le,
        mul_comm (ℓ : ℝ) (2 / ξ), Real.rpow_mul ha.le, Real.rpow_natCast, inv_pow]
      gcongr
    have hG : ‖Complex.Gamma ((σR : ℂ) + ((2 / ξ : ℝ) : ℂ) * (ℓ : ℂ))‖ =
        Real.Gamma (σR + (ℓ : ℝ) * (2 / ξ)) := by
      rw [show (σR : ℂ) + ((2 / ξ : ℝ) : ℂ) * (ℓ : ℂ) =
          ((σR + (ℓ : ℝ) * (2 / ξ) : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by
          rw [← hdiv]; exact div_pos (hs_pos ℓ) hξ)).le]
    have hterm : ‖Complex.genWrightTerm ![(σR : ℂ)] ![2 / ξ] ![ν + 1] ![1]
          ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖ =
        Real.Gamma (σR + (ℓ : ℝ) * (2 / ξ)) / ((ℓ.factorial : ℝ) *
          ‖Complex.Gamma (ν + 1 + (ℓ : ℂ))‖) * ((y ^ 2 / 4) ^ ℓ * (b.re ^ (2 / ξ))⁻¹ ^ ℓ) := by
      rw [Complex.genWrightTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
      rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, hG, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity),
        show y ^ 2 / (4 * b.re ^ (2 / ξ)) = (y ^ 2 / 4) * (b.re ^ (2 / ξ))⁻¹ by ring, mul_pow]
      ring
    rw [show -(μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ)) / ξ =
        -((μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ)) / ξ) by ring, hdiv, hterm]
    calc c ℓ * (ξ⁻¹ * Real.Gamma (σR + (ℓ : ℝ) * (2 / ξ)) * a.re ^ (-(σR + (ℓ : ℝ) * (2 / ξ))))
        ≤ c ℓ * (ξ⁻¹ * Real.Gamma (σR + (ℓ : ℝ) * (2 / ξ)) *
            ((a.re ^ σR)⁻¹ * (b.re ^ (2 / ξ))⁻¹ ^ ℓ)) := by
          dsimp only [c, K]; gcongr
          exact mul_nonneg (inv_nonneg.mpr hξ.le) (Real.Gamma_pos_of_pos (by
            rw [← hdiv]; exact div_pos (hs_pos ℓ) hξ)).le
      _ = ((K / ξ) / a.re ^ σR) * (Real.Gamma (σR + (ℓ : ℝ) * (2 / ξ)) /
            ((ℓ.factorial : ℝ) * ‖Complex.Gamma (ν + 1 + (ℓ : ℂ))‖) *
            ((y ^ 2 / 4) ^ ℓ * (b.re ^ (2 / ξ))⁻¹ ^ ℓ)) := by
          dsimp only [c]; ring
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ‖(x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)‖ ≤
        ∑' ℓ : ℕ, ENNReal.ofReal (B ℓ x) := by
    intro x (hx : 0 < x)
    let z : ℂ := ((x * y : ℝ) : ℂ)
    have hwb := Complex.summable_norm_wrightBessel_term (by norm_num : (-1 : ℝ) < 1) ν ((z / 2) ^ 2)
    have hpt_sum : Summable fun ℓ : ℕ ↦ B ℓ x := by
      refine (hwb.mul_left (x ^ (μ.re + ν.re + 1 / 2) * Real.exp (-a.re * x ^ ξ) * K)).congr
        fun ℓ ↦ ?_
      dsimp only [B, c, z]
      rw [Complex.ofReal_one, one_mul, norm_div, norm_pow, norm_neg, norm_pow, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (mul_pos hx hy).le, Complex.norm_two, norm_mul,
        Complex.norm_natCast, show (x * y / 2) ^ 2 = x ^ 2 * (y ^ 2 / 4) by ring, mul_pow,
        ← pow_mul x 2 ℓ, ← Real.rpow_natCast x (2 * ℓ), Nat.cast_mul, Nat.cast_ofNat,
        show x ^ (μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ) - 1) =
          x ^ (μ.re + ν.re + 1 / 2) * x ^ (2 * (ℓ : ℝ)) by
          rw [← Real.rpow_add hx]; congr 1; ring]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ hB_nn ℓ hx) hpt_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Complex.besselJ_eq_cpow_mul_wrightBessel, Complex.wrightBessel_def, norm_mul, norm_mul,
      norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
      ← Complex.ofReal_cpow hx.le ξ, show (-a * ((x ^ ξ : ℝ) : ℂ)).re = -a.re * x ^ ξ by simp,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hx.le,
      Real.sqrt_eq_rpow x, show (((x * y : ℝ) : ℂ) / 2) = (x : ℂ) * ((y / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.mul_cpow_ofReal_nonneg hx.le (by positivity), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hbd_wb := norm_tsum_le_tsum_norm hwb
    rw [show (((x * y : ℝ) : ℂ) / 2) = (x : ℂ) * ((y / 2 : ℝ) : ℂ) by push_cast; ring] at hbd_wb
    calc x ^ μ.re * Real.exp (-a.re * x ^ ξ) * (x ^ (1 / 2 : ℝ) * √y) *
          (x ^ ν.re * ‖((y / 2 : ℝ) : ℂ) ^ ν‖ *
            ‖∑' ℓ : ℕ, (-((x : ℂ) * ((y / 2 : ℝ) : ℂ)) ^ 2) ^ ℓ /
              ((ℓ.factorial : ℂ) * Complex.Gamma (ν + 1 + ((1 : ℝ) : ℂ) * (ℓ : ℂ)))‖)
        ≤ x ^ μ.re * Real.exp (-a.re * x ^ ξ) * (x ^ (1 / 2 : ℝ) * √y) *
            (x ^ ν.re * ‖((y / 2 : ℝ) : ℂ) ^ ν‖ *
              ∑' ℓ : ℕ, ‖(-((x : ℂ) * ((y / 2 : ℝ) : ℂ)) ^ 2) ^ ℓ /
                ((ℓ.factorial : ℂ) * Complex.Gamma (ν + 1 + ((1 : ℝ) : ℂ) * (ℓ : ℂ)))‖) := by
          gcongr
      _ = ∑' ℓ : ℕ, B ℓ x := by
          rw [← mul_assoc _ (_ * _) (∑' _, _), ← tsum_mul_left]
          refine tsum_congr fun ℓ ↦ ?_
          dsimp only [B, c, K]
          rw [show (x : ℂ) * ((y / 2 : ℝ) : ℂ) = ((x * y / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_one, one_mul, norm_div, norm_pow, norm_neg, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
            Complex.norm_natCast, show (x * y / 2) ^ 2 = x ^ 2 * (y ^ 2 / 4) by ring, mul_pow,
            ← pow_mul x 2 ℓ, ← Real.rpow_natCast x (2 * ℓ), Nat.cast_mul, Nat.cast_ofNat,
            show x ^ (μ.re + ν.re + 3 / 2 + 2 * (ℓ : ℝ) - 1) =
              x ^ μ.re * x ^ (1 / 2 : ℝ) * x ^ ν.re * x ^ (2 * (ℓ : ℝ)) by
              rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring]
          ring
  have hB_int_sum : Summable fun ℓ : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), B ℓ x :=
    Summable.of_nonneg_of_le (fun ℓ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ hB_nn ℓ hx)
      hB_val (hsum0.mul_left ((K / ξ) / a.re ^ σR))
  have hlin : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ),
        ‖(x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
          (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)‖) ≤
      ENNReal.ofReal (((K / ξ) * ∑' ℓ : ℕ, ‖Complex.genWrightTerm ![(σR : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖) / a.re ^ σR) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g.norm (Eventually.of_forall fun _ ↦
      norm_nonneg _)]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ‖(x : ℂ) ^ μ *
            Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) * (Real.sqrt (x * y) : ℂ) *
            Complex.besselJ ν ((x * y : ℝ) : ℂ)‖
        ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∑' ℓ : ℕ, ENNReal.ofReal (B ℓ x) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
      _ = ∑' ℓ : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (B ℓ x) :=
          lintegral_tsum fun ℓ ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hB_int ℓ).1.aemeasurable
      _ = ∑' ℓ : ℕ, ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), B ℓ x) :=
          tsum_congr fun ℓ ↦ (ofReal_integral_eq_lintegral_ofReal (hB_int ℓ)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hx ↦
              hB_nn ℓ hx))).symm
      _ = ENNReal.ofReal (∑' ℓ : ℕ, ∫ x in Set.Ioi (0 : ℝ), B ℓ x) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hx ↦
            hB_nn ℓ hx) hB_int_sum).symm
      _ ≤ ENNReal.ofReal (((K / ξ) * ∑' ℓ : ℕ, ‖Complex.genWrightTerm ![(σR : ℂ)] ![2 / ξ]
            ![ν + 1] ![1] ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖) / a.re ^ σR) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hts := Summable.tsum_le_tsum hB_val hB_int_sum (hsum0.mul_left ((K / ξ) / a.re ^ σR))
          rw [tsum_mul_left] at hts
          exact hts.trans_eq (by ring)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (div_nonneg hK_nn hξ.le)
    (tsum_nonneg fun _ ↦ norm_nonneg _)) (Real.rpow_pos_of_pos ha _).le)).mp hlin

private lemma summable_exp_series_of_weighted {Θ : ℕ → ℂ} {b c : ℂ} {ξ σR x : ℝ}
    (hb : 0 < b.re) (hc : 0 ≤ c.re) (hσR : 0 < σR) (hx : 0 < x)
    (hΘ : Summable fun k : ℕ ↦ ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR)) :
    Summable fun k : ℕ ↦
      ‖(Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))‖ := by
  have hnorm_term : ∀ k : ℕ,
      ‖(Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))‖ =
        (‖Θ k‖ / (k.factorial : ℝ)) * Real.exp (-(k : ℝ) * (c.re * x ^ ξ)) := fun k ↦ by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, ← Complex.ofReal_cpow hx.le ξ]
    congr 2
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.neg_im,
      Complex.natCast_im, neg_zero, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rcases hc.eq_or_lt with hcre0 | hcre_pos
  · refine ((hΘ.mul_right (b.re ^ σR)).congr fun k ↦ ?_)
    rw [hnorm_term, ← hcre0, zero_mul, mul_zero, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp [(Real.rpow_pos_of_pos hb σR).ne']
  · let u : ℝ := c.re * x ^ ξ
    have hu : 0 < u := mul_pos hcre_pos (Real.rpow_pos_of_pos hx ξ)
    let M : ℝ := max b.re c.re
    have hM : 0 < M := lt_of_lt_of_le hb (le_max_left _ _)
    have hlim : Tendsto (fun k : ℕ ↦ σR * (Real.log (M * ((k : ℝ) + 1)) / ((k : ℝ) + 1)) -
        u * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (-u)) := by
      have h1 : Tendsto (fun k : ℕ ↦ Real.log (M * ((k : ℝ) + 1)) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have hsplit (k : ℕ) : Real.log (M * ((k : ℝ) + 1)) / ((k : ℝ) + 1) =
            Real.log M / ((k : ℝ) + 1) + Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) := by
          rw [Real.log_mul hM.ne' (by positivity), add_div]
        simp_rw [hsplit]
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
          (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at h
        exact h.congr fun k ↦ by field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring
      simpa using (h1.const_mul σR).sub (h2.const_mul u)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (neg_lt_zero.mpr hu)))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hΘ.comp_injective (add_left_injective N))
    let k := n + N
    have hk : N ≤ k := Nat.le_add_left N n
    have hneg := hN k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_le : σR * Real.log (b.re + (k : ℝ) * c.re) - (k : ℝ) * u ≤ 0 := by
      have hleM : b.re + (k : ℝ) * c.re ≤ M * ((k : ℝ) + 1) := by
        nlinarith [le_max_left b.re c.re, le_max_right b.re c.re, Nat.cast_nonneg (α := ℝ) k]
      have hlg : Real.log (b.re + (k : ℝ) * c.re) ≤ Real.log (M * ((k : ℝ) + 1)) :=
        Real.log_le_log (by positivity) hleM
      have hm := mul_lt_mul_of_pos_right hneg hk1_pos
      rw [zero_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hk1_pos.ne', mul_assoc,
        div_mul_cancel₀ _ hk1_pos.ne'] at hm
      nlinarith
    have hprod_le : (b.re + (k : ℝ) * c.re) ^ σR * Real.exp (-(k : ℝ) * u) ≤ 1 := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    dsimp only [Function.comp_apply]
    change ‖(Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))‖ ≤ _
    rw [hnorm_term, show (‖Θ k‖ / (k.factorial : ℝ)) * Real.exp (-(k : ℝ) * u) =
        (‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR)) *
          ((b.re + (k : ℝ) * c.re) ^ σR * Real.exp (-(k : ℝ) * u)) by
      field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < b.re + (k : ℝ) * c.re) σR).ne']]
    exact mul_le_of_le_one_right (by positivity) hprod_le

private lemma master_fubini_and_eval {Θ : ℕ → ℂ} {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 0 < ξ) (hb : 0 < b.re) (hc : 0 ≤ c.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hsum0 : Summable fun ℓ : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖)
    (hint_k : ∀ k : ℕ, IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)))
    (heval_k : ∀ k : ℕ, besselFoxWrightIntegral1 μ ξ (b + (k : ℂ) * c) ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ) * (b + (k : ℂ) * c) ^ foxWrightSigma μ ξ ν)) *
        Complex.genWright 1 1 ![foxWrightSigma μ ξ ν] ![2 / ξ] ![ν + 1] ![1]
          (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))))
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      besselFoxWrightIntegral2 Θ μ ξ b c ν y ∧
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  have hσR : 0 < σ.re := by
    dsimp [σ]; rw [foxWrightSigma_re]
    exact div_pos (by rw [Complex.add_re] at hμν; linarith) (by positivity)
  let G : ℕ → ℝ → ℂ := fun k x ↦ (Θ k / (k.factorial : ℂ)) *
    ((x : ℂ) ^ μ * Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ))
  have hG_int (k : ℕ) : Integrable (G k) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hint_k k).const_mul (Θ k / (k.factorial : ℂ))
  let C₀ : ℝ := (‖((y / 2 : ℝ) : ℂ) ^ ν‖ * Real.sqrt y / ξ) *
    ∑' ℓ : ℕ, ‖Complex.genWrightTerm ![(↑σ.re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
      ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖
  have hG_norm_le (k : ℕ) : ∫ x in Set.Ioi (0 : ℝ), ‖G k x‖ ≤
      C₀ * (‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σ.re)) := by
    have hba : b.re ≤ (b + (k : ℂ) * c).re := by
      have : (b + (k : ℂ) * c).re = b.re + (k : ℝ) * c.re := by simp
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]
    have hre_eq : (b + (k : ℂ) * c).re = b.re + (k : ℝ) * c.re := by simp
    dsimp only [G]
    simp_rw [norm_mul (Θ k / (k.factorial : ℂ)), integral_const_mul, norm_div, Complex.norm_natCast]
    calc (‖Θ k‖ / (k.factorial : ℝ)) * ∫ x in Set.Ioi (0 : ℝ),
          ‖(x : ℂ) ^ μ * Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) *
            (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)‖
        ≤ (‖Θ k‖ / (k.factorial : ℝ)) * (C₀ / (b + (k : ℂ) * c).re ^ σ.re) :=
          mul_le_mul_of_nonneg_left
            (integral_norm_besselIntegrand_le hξ hb hba hy hμν hsum0 (hint_k k)) (by positivity)
      _ = C₀ * (‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σ.re)) := by
          rw [hre_eq]; ring
  have hG_sum : Summable fun k : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖G k x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm_le
      (hΘ.mul_left C₀)
  have hpref_ne : (y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ)) ≠ 0 :=
    div_ne_zero (cpow_ne_zero_of_ne_zero' (Complex.ofReal_ne_zero.mpr hy.ne') _)
      (mul_ne_zero (cpow_ne_zero_of_ne_zero' two_ne_zero ν) (Complex.ofReal_ne_zero.mpr hξ.ne'))
  have hterm_eq (k : ℕ) : (Θ k / (k.factorial : ℂ)) *
      besselFoxWrightIntegral1 μ ξ (b + (k : ℂ) * c) ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ((Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))) := by
    have hbk_pos : 0 < (b + (k : ℂ) * c).re := by
      have : (b + (k : ℂ) * c).re = b.re + (k : ℝ) * c.re := by simp
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]
    have hbk_ne : b + (k : ℂ) * c ≠ 0 := fun h ↦ by simp [h] at hbk_pos
    rw [heval_k k]; dsimp only [σ]; rw [Complex.cpow_neg (b + (k : ℂ) * c) (foxWrightSigma μ ξ ν)]
    field_simp [cpow_ne_zero_of_ne_zero' two_ne_zero ν, Complex.ofReal_ne_zero.mpr hξ.ne',
      cpow_ne_zero_of_ne_zero' hbk_ne (foxWrightSigma μ ξ ν)]
  have hrhs_sum : Summable fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hG_sum.mul_left ‖((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ)))⁻¹‖)
    have hid : (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) =
        ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ)))⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ), G k x := by
      dsimp only [G]
      rw [integral_const_mul, ← besselFoxWrightIntegral1_def, hterm_eq k, inv_mul_cancel_left₀
        hpref_ne]
    rw [hid, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (G k)) (norm_nonneg _)
  have hpt_hasSum : ∀ x ∈ Set.Ioi (0 : ℝ), HasSum (fun k : ℕ ↦ G k x)
      ((x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
        (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) := by
    intro x (hx : 0 < x)
    have hexp_sum := (summable_exp_series_of_weighted (ξ := ξ) hb hc hσR hx hΘ).of_norm
    refine (((hexp_sum.hasSum.mul_left ((x : ℂ) ^ μ *
      Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)))).mul_right (Real.sqrt (x * y) : ℂ)).mul_right
      (Complex.besselJ ν ((x * y : ℝ) : ℂ))).congr_fun fun k ↦ ?_
    dsimp only [G]
    have hexp : Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
        Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) =
        Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ) ^ (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -(Θ k / (k.factorial : ℂ)) * (x : ℂ) ^ μ *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ) * hexp
  have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), HasSum (fun k : ℕ ↦ G k x)
      ((x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
        (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt_hasSum)
  have hlin_lt_top : (∫⁻ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, ‖G k x‖ₑ) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hG_int k).1.eNorm]
    simp_rw [fun k ↦ show (∫⁻ x in Set.Ioi (0 : ℝ), ‖G k x‖ₑ) =
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖G k x‖) by
      rw [ofReal_integral_eq_lintegral_ofReal (hG_int k).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm (G k x)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_sum]
    exact ENNReal.ofReal_lt_top
  have hswap_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
    ⟨aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun N x ↦ ∑ k ∈ Finset.range N, G k x)
      (fun N ↦ by rw [← Finset.sum_fn]; exact Finset.aestronglyMeasurable_sum _ fun k _ ↦
        (hG_int k).1)
      (by filter_upwards [hlim] with x hx using hx.tendsto_sum_nat),
      lt_of_le_of_lt (lintegral_mono_ae (by
        filter_upwards [hlim] with x hx; rw [← hx.tsum_eq]; exact eNorm_tsum_le_tsum_eNorm))
        hlin_lt_top⟩
  have hhasSum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hfubini : (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      besselFoxWrightIntegral2 Θ μ ξ b c ν y := by
    rw [← integral_congr_ae (by filter_upwards [hlim] with x hx using hx.tsum_eq),
      ← hhasSum_int.tsum_eq, besselFoxWrightIntegral2_def]
    exact tsum_congr fun k ↦ integral_const_mul (Θ k / (k.factorial : ℂ)) _
  refine ⟨hrhs_sum, hswap_int, hfubini, ?_⟩
  rw [besselFoxWrightIntegral2_eq_tsum_besselFoxWrightIntegral1, ← tsum_mul_left]
  exact tsum_congr hterm_eq

private lemma summable_dom0_of_one_lt (μ : ℂ) {ξ : ℝ} (hξ : 1 < ξ) (b ν : ℂ) (y : ℝ) :
    Summable fun ℓ : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ) ℓ‖ := by
  have hξ0 : 0 < ξ := zero_lt_one.trans hξ
  have hΔ : -1 < Complex.genWrightDelta ![2 / ξ] ![1] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    linarith [(div_lt_iff₀ hξ0).mpr (show (2 : ℝ) < 2 * ξ by linarith)]
  refine (Complex.summable_norm_genWright_term (α := ![2 / ξ])
    ![(↑(foxWrightSigma μ ξ ν).re : ℂ)]
    (fun i ↦ by fin_cases i; exact (div_pos two_pos hξ0).le) ![ν + 1] (β := ![1])
    (by simpa [Complex.genWrightDelta_def] using hΔ)
    ((y ^ 2 / (4 * b.re ^ (2 / ξ)) : ℝ) : ℂ)).congr fun ℓ ↦ ?_
  rw [Complex.genWrightTerm_def]

private lemma summable_dom0_one (μ b ν : ℂ) {y : ℝ} (hy : 0 < y) (hyb : y < b.re) :
    Summable fun ℓ : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ 1 ν).re : ℂ)] ![2 / (1 : ℝ)] ![ν + 1] ![1]
        ((y ^ 2 / (4 * b.re ^ (2 / (1 : ℝ))) : ℝ) : ℂ) ℓ‖ := by
  have hb : 0 < b.re := hy.trans hyb
  have hΔ : Complex.genWrightDelta ![2 / (1 : ℝ)] ![1] = -1 := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]; norm_num
  have hρ : Complex.genWrightRadius ![2 / (1 : ℝ)] ![1] = 1 / 4 := by
    rw [Complex.genWrightRadius_def, Fin.prod_univ_one, Fin.prod_univ_one]
    norm_num [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
  have hz : ‖((y ^ 2 / (4 * b.re ^ (2 / (1 : ℝ))) : ℝ) : ℂ)‖ <
      Complex.genWrightRadius ![2 / (1 : ℝ)] ![1] := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two, div_lt_iff₀ (by positivity)]
    nlinarith
  exact Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one
    ![(↑(foxWrightSigma μ 1 ν).re : ℂ)] ![ν + 1]
    (fun i ↦ by fin_cases i; norm_num) (fun j ↦ by fin_cases j; norm_num) hΔ hz

private lemma summable_weighted_of_bounded {Θ : ℕ → ℂ} (hΘ : ∃ M : ℝ, ∀ k : ℕ, ‖Θ k‖ ≤ M)
    {b c : ℂ} (hb : 0 < b.re) (hc : 0 ≤ c.re) {σR : ℝ} (hσR : 0 < σR) :
    Summable fun k : ℕ ↦ ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR) := by
  obtain ⟨M, hM⟩ := hΘ
  let K : ℝ := max M 0 / b.re ^ σR
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial 1 |>.mul_left K)
  rw [one_pow]
  have hrpow : b.re ^ σR ≤ (b.re + (k : ℝ) * c.re) ^ σR :=
    Real.rpow_le_rpow hb.le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]) hσR.le
  calc ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR)
      ≤ max M 0 / ((k.factorial : ℝ) * b.re ^ σR) := by
        gcongr; exact (hM k).trans (le_max_left M 0)
    _ = K * (1 / (k.factorial : ℝ)) := by dsimp only [K]; ring

/-- Weighted series-integral and Fubini evaluation of $F_2$ in $\xi > 1$ (shifted-power form): for
$\xi > 1$, $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) \ge 0$, $y > 0$, $\mathrm{Re}(\mu + \nu) > -3/2$,
and $\sum_k \|\Theta(k)\| / (k!\,\mathrm{Re}(b + k c)^{\mathrm{Re}(\sigma)}) < \infty$, the
Fox--Wright series is norm-summable, the swapped integral is Bochner integrable and equals $F_2$,
and $F_2$ equals the shifted-power ${}_1\Psi_1$ series. -/
theorem besselFoxWrightIntegral2_eq_tsum_cpow_of_one_lt {Θ : ℕ → ℂ} {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 ≤ c.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      besselFoxWrightIntegral2 Θ μ ξ b c ν y ∧
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  exact master_fubini_and_eval (zero_lt_one.trans hξ) hb hc hy hμν
    (summable_dom0_of_one_lt μ hξ b ν y)
    (fun k ↦ integrableOn_besselFoxWrightIntegral1_of_one_lt hξ
      (by simp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]) hy hμν)
    (fun k ↦ besselFoxWrightIntegral1_eq_foxWright_of_one_lt hξ
      (by simp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]) hy hμν) hΘ

/-- Weighted series-integral and Fubini evaluation of $F_2$ at $\xi = 1$ inside $0 < y <
\mathrm{Re}(b)$ (shifted-power form). -/
theorem besselFoxWrightIntegral2_eq_tsum_cpow_one {Θ : ℕ → ℂ} {μ b c ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 ≤ c.re) (hμν : -3 / 2 < (μ + ν).re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      besselFoxWrightIntegral2 Θ μ 1 b c ν y ∧
    besselFoxWrightIntegral2 Θ μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  have hb : 0 < b.re := hy.trans hyb
  have hsq : ∀ k : ℕ, (b + (k : ℂ) * c) ^ (((2 / (1 : ℝ) : ℝ) : ℂ)) = (b + (k : ℂ) * c) ^ 2 :=
    fun k ↦ by rw [show (2 / (1 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Complex.ofReal_natCast,
      Complex.cpow_natCast]
  have hvec : (![2 / (1 : ℝ)] : Fin 1 → ℝ) = ![2] := by funext i; fin_cases i; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := master_fubini_and_eval one_pos hb hc hy hμν
    (summable_dom0_one μ b ν hy hyb)
    (fun k ↦ integrableOn_besselFoxWrightIntegral1_one hy
      (by simp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]) hμν)
    (fun k ↦ by
      rw [besselFoxWrightIntegral1_eq_foxWright_one hy
        (by simp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]) hμν,
        hvec, hsq k, Complex.ofReal_one, mul_one]) hΘ
  refine ⟨h1.congr fun k ↦ by rw [hvec, hsq k],
    h2.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp).trans h3, ?_⟩
  rw [h4, Complex.ofReal_one, mul_one]; congr 1; exact tsum_congr fun k ↦ by rw [hvec, hsq k]

/-- Weighted Pochhammer-ratio evaluation of $F_2$ in $\xi > 1$: for $\xi > 1$, $\mathrm{Re}(b) > 0$,
$c \ne 0$, $\mathrm{Re}(c) \ge 0$, $y > 0$, $\mathrm{Re}(\mu + \nu) > -3/2$, and weighted
summability of $\Theta$, $F_2(\mu, \xi, b, c, \nu, y)$ equals $\frac{y^{\nu + 1/2}}{2^\nu b^\sigma
\xi} \sum_{k=0}^\infty \frac{\Theta(k)}{k!} \bigl(\frac{(b/c)_k}{(1 + b/c)_k}\bigr)^\sigma
{}_1\Psi_1$. -/
theorem besselFoxWrightIntegral2_eq_tsum_pochhammer_of_one_lt {Θ : ℕ → ℂ} {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc0 : c ≠ 0) (hc : 0 ≤ c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hbs_ne : b ^ σ ≠ 0 := cpow_ne_zero_of_ne_zero' hb_ne σ
  calc besselFoxWrightIntegral2 Θ μ ξ b c ν y
      = ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
          ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
            Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) :=
        (besselFoxWrightIntegral2_eq_tsum_cpow_of_one_lt hξ hb hc hy hμν hΘ).2.2.2
    _ = ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
          (b ^ σ * ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
            Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))) := by
        rw [← mul_assoc]; congr 1
        field_simp [cpow_ne_zero_of_ne_zero' two_ne_zero ν, hbs_ne,
          Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hξ).ne']
    _ = _ := by
        congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [← cpow_pochhammer_ratio_div_cpow_eq hb hc0 hc σ k]; field_simp [hbs_ne]

/-- Weighted Pochhammer-ratio evaluation of $F_2$ at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$. -/
theorem besselFoxWrightIntegral2_eq_tsum_pochhammer_one {Θ : ℕ → ℂ} {μ b c ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc0 : c ≠ 0) (hc : 0 ≤ c.re) (hμν : -3 / 2 < (μ + ν).re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    besselFoxWrightIntegral2 Θ μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ
  have hb : 0 < b.re := hy.trans hyb
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hbs_ne : b ^ σ ≠ 0 := cpow_ne_zero_of_ne_zero' hb_ne σ
  calc besselFoxWrightIntegral2 Θ μ 1 b c ν y
      = ((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
          ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
            Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) :=
        (besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc hμν hΘ).2.2.2
    _ = ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
          (b ^ σ * ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
            Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
        rw [← mul_assoc]; congr 1; field_simp [cpow_ne_zero_of_ne_zero' two_ne_zero ν, hbs_ne]
    _ = _ := by
        congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [← cpow_pochhammer_ratio_div_cpow_eq hb hc0 hc σ k]; field_simp [hbs_ne]

/-- Bounded-$\Theta$ Pochhammer-ratio evaluation of $F_2$ in $\xi > 1$ for $\mathrm{Re}(b) > 0$,
$c \ne 0$, $\mathrm{Re}(c) \ge 0$, $y > 0$, and $\mathrm{Re}(\mu + \nu) > -3/2$. -/
theorem besselFoxWrightIntegral2_eq_foxWright_of_one_lt {Θ : ℕ → ℂ}
    (hΘ : ∃ M : ℝ, ∀ k : ℕ, ‖Θ k‖ ≤ M) {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc0 : c ≠ 0) (hc : 0 ≤ c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ ξ ν
    besselFoxWrightIntegral2 Θ μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  have hσR : 0 < (foxWrightSigma μ ξ ν).re := by
    rw [foxWrightSigma_re]
    exact div_pos (by rw [Complex.add_re] at hμν; linarith)
      (mul_pos two_pos (zero_lt_one.trans hξ))
  exact besselFoxWrightIntegral2_eq_tsum_pochhammer_of_one_lt hξ hb hc0 hc hy hμν
    (summable_weighted_of_bounded hΘ hb hc hσR)

/-- Bounded-$\Theta$ Pochhammer-ratio evaluation of $F_2$ at $\xi = 1$ for $0 < y < \mathrm{Re}(b)$,
$c \ne 0$, $\mathrm{Re}(c) \ge 0$, and $\mathrm{Re}(\mu + \nu) > -3/2$. -/
theorem besselFoxWrightIntegral2_eq_foxWright_one {Θ : ℕ → ℂ}
    (hΘ : ∃ M : ℝ, ∀ k : ℕ, ‖Θ k‖ ≤ M) {μ b c ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc0 : c ≠ 0) (hc : 0 ≤ c.re) (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ 1 ν
    besselFoxWrightIntegral2 Θ μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  have hσR : 0 < (foxWrightSigma μ 1 ν).re := by
    rw [foxWrightSigma_re]; exact div_pos (by rw [Complex.add_re] at hμν; linarith) (by positivity)
  exact besselFoxWrightIntegral2_eq_tsum_pochhammer_one hy hyb hc0 hc hμν
    (summable_weighted_of_bounded hΘ (hy.trans hyb) hc hσR)

/-- Coercion compatibility of `ascPochhammer` evaluation from `ℝ` to `ℂ`. -/
theorem real_pochhammer_cast (x : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  change Complex.ofRealHom ((ascPochhammer ℝ k).eval x) =
    (ascPochhammer ℂ k).eval (Complex.ofRealHom x)
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]

private lemma ascPochhammer_eval_pos (m : ℕ) {w : ℝ} (hw : 0 < w) :
    0 < (ascPochhammer ℝ m).eval w := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ofReal_pochhammer_foxWright_term (t b c σ a ν w : ℝ) (hb : 0 < b) (hc : 0 < c)
    (k : ℕ) :
    (((t / (k.factorial : ℝ)) *
        (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
        Real.genWright 1 1 ![σ] ![a] ![ν + 1] ![1] w : ℝ) : ℂ) =
      ((t : ℂ) / (k.factorial : ℂ)) *
        (((ascPochhammer ℂ k).eval ((b : ℂ) / (c : ℂ)) /
          (ascPochhammer ℂ k).eval (1 + (b : ℂ) / (c : ℂ))) ^ (σ : ℂ)) *
        Complex.genWright 1 1 ![(σ : ℂ)] ![a] ![(ν : ℂ) + 1] ![1] (w : ℂ) := by
  have hrat_nn : 0 ≤ (ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c) :=
    div_nonneg (ascPochhammer_eval_pos k (div_pos hb hc)).le
      (ascPochhammer_eval_pos k (by positivity)).le
  have hα : (fun i : Fin 1 ↦ ((![σ] i : ℝ) : ℂ)) = ![(σ : ℂ)] := by funext i; fin_cases i; rfl
  have hβ : (fun j : Fin 1 ↦ ((![ν + 1] j : ℝ) : ℂ)) = ![(ν : ℂ) + 1] := by
    funext j; fin_cases j; simp
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div t, Complex.ofReal_natCast,
    Complex.ofReal_cpow hrat_nn, Complex.ofReal_div ((ascPochhammer ℝ k).eval (b / c)),
    real_pochhammer_cast, real_pochhammer_cast, Complex.ofReal_genWright 1 1, hα, hβ]
  push_cast; rfl

/-- Real bounded-$\Theta$ Pochhammer-ratio evaluation of $F_2$ in $\xi > 1$ for $b > 0$, $c > 0$,
$y > 0$, and $\mu + \nu > -3/2$. -/
theorem realBesselFoxWrightIntegral2_eq_foxWright_of_one_lt {Θ : ℕ → ℝ}
    (hΘ : ∃ M : ℝ, ∀ k : ℕ, |Θ k| ≤ M) {μ ξ b c ν y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y) (hμν : -3 / 2 < μ + ν) :
    let σ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    realBesselFoxWrightIntegral2 Θ μ ξ b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) := by
  intro σ; obtain ⟨M, hM⟩ := hΘ; apply Complex.ofReal_injective
  have heq := besselFoxWrightIntegral2_eq_foxWright_of_one_lt
    (Θ := fun k ↦ (Θ k : ℂ)) (μ := (μ : ℂ)) (b := (b : ℂ)) (c := (c : ℂ)) (ν := (ν : ℂ))
    ⟨M, fun k ↦ by simpa using hM k⟩ hξ (by simpa using hb) (Complex.ofReal_ne_zero.mpr hc.ne')
    (by simpa using hc.le) hy (by simpa [Complex.add_re] using hμν)
  dsimp only at heq
  have hsig : foxWrightSigma (μ : ℂ) ξ (ν : ℂ) = (σ : ℂ) := foxWrightSigma_ofReal μ ξ ν
  simp_rw [hsig] at heq
  rw [ofReal_realBesselFoxWrightIntegral2 Θ μ ξ b c ν hy.le, heq,
    Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  · rw [Complex.ofReal_div (y ^ (ν + 1 / 2)), Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow hy.le, Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow hb.le]
    push_cast; rfl
  · refine tsum_congr fun k ↦ ((ofReal_pochhammer_foxWright_term _ b c σ _ ν _ hb hc k).trans
      ?_).symm
    congr 2; rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : 0 ≤ b + (k : ℝ) * c)]; push_cast; rfl

/-- Real bounded-$\Theta$ Pochhammer-ratio evaluation of $F_2$ at $\xi = 1$ for $0 < y < b$,
$c > 0$, and $\mu + \nu > -3/2$. -/
theorem realBesselFoxWrightIntegral2_eq_foxWright_one {Θ : ℕ → ℝ}
    (hΘ : ∃ M : ℝ, ∀ k : ℕ, |Θ k| ≤ M) {μ b c ν y : ℝ}
    (hy : 0 < y) (hyb : y < b) (hc : 0 < c) (hμν : -3 / 2 < μ + ν) :
    let σ := μ + ν + 3 / 2
    realBesselFoxWrightIntegral2 Θ μ 1 b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2)) := by
  intro σ; have hb : 0 < b := hy.trans hyb; obtain ⟨M, hM⟩ := hΘ; apply Complex.ofReal_injective
  have heq := besselFoxWrightIntegral2_eq_foxWright_one
    (Θ := fun k ↦ (Θ k : ℂ)) (μ := (μ : ℂ)) (b := (b : ℂ)) (c := (c : ℂ)) (ν := (ν : ℂ))
    ⟨M, fun k ↦ by simpa using hM k⟩ hy (by simpa using hyb) (Complex.ofReal_ne_zero.mpr hc.ne')
    (by simpa using hc.le) (by simpa [Complex.add_re] using hμν)
  dsimp only at heq
  have hsig : foxWrightSigma (μ : ℂ) 1 (ν : ℂ) = (σ : ℂ) := by
    rw [foxWrightSigma_ofReal]; dsimp [σ]; congr 1; ring
  simp_rw [hsig] at heq
  rw [ofReal_realBesselFoxWrightIntegral2 Θ μ 1 b c ν hy.le, heq,
    Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  · rw [Complex.ofReal_div (y ^ (ν + 1 / 2)), Complex.ofReal_mul, Complex.ofReal_cpow hy.le,
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow hb.le]; push_cast; rfl
  · refine tsum_congr fun k ↦ ((ofReal_pochhammer_foxWright_term _ b c σ _ ν _ hb hc k).trans
      ?_).symm
    congr 1; push_cast; rfl

/-- Negative-$c$ counterexample for $F_2$ ($\Theta \equiv 1$, $\xi = 2 > 1$, $b = 1 > 0$,
$c = -2$, $\mu = 1$, $\nu = -1/2$, $y = 1$): every stated assumption ($\Theta$ bounded, $\xi > 0$,
$\mathrm{Re}(b) > 0$, plus $y > 0$, $\mu + \nu = 1/2 > -1/2$, $\xi > 1$) holds, yet for every
$k \ge 1$ the $k$-th integrand of $F_2$ fails to be integrable on $(0, \infty)$. -/
theorem counterexample_besselFoxWrightIntegral2_neg_c :
    let Θ : ℕ → ℝ := fun _ ↦ 1
    let μ : ℝ := 1; let ξ : ℝ := 2; let b : ℝ := 1; let c : ℝ := -2; let ν : ℝ := -1 / 2
    let y : ℝ := 1
    (∀ k : ℕ, |Θ k| ≤ 1) ∧ 1 < ξ ∧ 0 < b ∧ 0 < y ∧ -1 / 2 < μ + ν ∧
      ∀ k : ℕ, 1 ≤ k → ¬ IntegrableOn
        (fun x : ℝ ↦ x ^ μ * Real.exp (-(b + (k : ℝ) * c) * x ^ ξ) *
          Real.sqrt (x * y) * Real.besselJ ν (x * y))
        (Set.Ioi (0 : ℝ)) := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun k hk hint ↦
    ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let f : ℝ → ℝ := fun x ↦ x ^ (1 : ℝ) * Real.exp (-(1 + (k : ℝ) * (-2)) * x ^ (2 : ℝ)) *
    Real.sqrt (x * 1) * Real.besselJ (-1 / 2) (x * 1)
  let c₀ : ℝ := (Real.sqrt (2 / Real.pi) / 2) * (Real.pi / 3)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let M : ℝ := ∫ x in Set.Ioi (0 : ℝ), ‖f x‖
  let m : ℕ := Nat.ceil (M / c₀)
  let S : Set ℝ := Set.Ioc (2 * Real.pi * ((m : ℝ) + 1)) (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 3)
  have hS_sub : S ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_trans (by positivity) hx.1
  have hpt : ∀ x ∈ S, ((m : ℝ) + 1) * (Real.sqrt (2 / Real.pi) / 2) ≤ ‖f x‖ := by
    intro x hx
    have hx0 : 0 < x := hS_sub hx
    have hxm : (m : ℝ) + 1 ≤ x := by nlinarith [hx.1, Real.two_le_pi, Nat.cast_nonneg (α := ℝ) m]
    have hexp1 : 1 ≤ Real.exp (-(1 + (k : ℝ) * (-2)) * x ^ (2 : ℝ)) := by
      rw [Real.one_le_exp_iff, Real.rpow_two]; nlinarith
    have hcos : 1 / 2 ≤ Real.cos x := by
      have hper : Real.cos x = Real.cos (x - 2 * Real.pi * ((m : ℝ) + 1)) := by
        have := Real.cos_add_int_mul_two_pi (x - 2 * Real.pi * ((m : ℝ) + 1)) ((m : ℤ) + 1)
        push_cast at this; rw [← this]; congr 1; ring
      rw [hper, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hx.2])
    dsimp only [f]
    rw [Real.norm_eq_abs, mul_assoc (_ * _), real_sqrt_mul_besselJ_neg_one_half hx0 one_pos,
      Real.rpow_one, mul_one, abs_mul, abs_mul, abs_mul, abs_of_pos hx0,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      abs_of_nonneg (by linarith)]
    calc ((m : ℝ) + 1) * (Real.sqrt (2 / Real.pi) / 2)
        = (((m : ℝ) + 1) * 1) * (Real.sqrt (2 / Real.pi) * (1 / 2)) := by ring
      _ ≤ (x * Real.exp (-(1 + (k : ℝ) * (-2)) * x ^ (2 : ℝ))) *
            (Real.sqrt (2 / Real.pi) * Real.cos x) :=
          mul_le_mul (mul_le_mul hxm hexp1 zero_le_one hx0.le)
            (mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  have hint_norm : IntegrableOn (fun x ↦ ‖f x‖) (Set.Ioi (0 : ℝ)) := hint.norm
  have hlow : ((m : ℝ) + 1) * c₀ ≤ ∫ x in S, ‖f x‖ := by
    have hm_mono := setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_norm.mono_set hS_sub) measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_comm] at hm_mono
    simpa only [c₀, add_sub_cancel_left] using hm_mono.trans_eq' (by ring)
  have hup : ∫ x in S, ‖f x‖ ≤ M :=
    setIntegral_mono_set hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hS_sub)
  have hm_gt : M / c₀ < (m : ℝ) + 1 := by dsimp [m]; linarith [Nat.le_ceil (M / c₀)]
  nlinarith [(div_lt_iff₀ hc₀).mp hm_gt]

/-- Sub-critical counterexample for $F_2$ ($\Theta_0 = 1$, $\Theta_k = 0$ for $k \ge 1$, $\xi =
1/2$, $b = 10$, $c = 1$, $\mu = 1$, $\nu = -1/2$, $y = 1$): $\Theta$ is bounded, $\xi > 0$, $b > 0$,
$c > 0$, $y > 0$, and $\mu + \nu = 1/2 > -1/2$, yet $F_2 > 0$ while the $k = 0$ Fox--Wright series
diverges and the series identity fails. -/
theorem counterexample_besselFoxWrightIntegral2_subcritical :
    let Θ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let μ : ℝ := 1; let ξ : ℝ := 1 / 2; let b : ℝ := 10; let c : ℝ := 1; let ν : ℝ := -1 / 2
    let y : ℝ := 1; let σ : ℝ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    (∀ k : ℕ, |Θ k| ≤ 1) ∧ 0 < ξ ∧ 0 < b ∧ 0 < c ∧ 0 < y ∧ -1 / 2 < μ + ν ∧
      0 < realBesselFoxWrightIntegral2 Θ μ ξ b c ν y ∧
      ¬ Summable (Complex.genWrightTerm ![(σ : ℂ)] ![2 / ξ] ![(ν : ℂ) + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b : ℂ) ^ ((2 / ξ : ℝ) : ℂ)))) ∧
      realBesselFoxWrightIntegral2 Θ μ ξ b c ν y ≠
        (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
          ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
            (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
            Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
              (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) := by
  dsimp only
  obtain ⟨_, _, _, _, _, hpos1, hnot_sum, _⟩ := counterexample_besselFoxWrightIntegral1_subcritical
  have hF2_eq : realBesselFoxWrightIntegral2 (fun k ↦ if k = 0 then 1 else 0)
      1 (1 / 2) 10 1 (-1 / 2) 1 = realBesselFoxWrightIntegral1 1 (1 / 2) 10 (-1 / 2) 1 := by
    rw [realBesselFoxWrightIntegral2_eq_tsum_realBesselFoxWrightIntegral1,
      tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
    simp
  have hrhs0 : ∑' k : ℕ, ((if k = 0 then (1 : ℝ) else 0) / (k.factorial : ℝ)) *
      (((ascPochhammer ℝ k).eval ((10 : ℝ) / 1) /
        (ascPochhammer ℝ k).eval (1 + (10 : ℝ) / 1)) ^
          ((2 * (1 : ℝ) + 2 * (-1 / 2 : ℝ) + 3) / (2 * (1 / 2 : ℝ)))) *
      Real.genWright 1 1 ![(2 * (1 : ℝ) + 2 * (-1 / 2 : ℝ) + 3) / (2 * (1 / 2 : ℝ))]
        ![2 / (1 / 2 : ℝ)] ![(-1 / 2 : ℝ) + 1] ![1]
        (-(1 : ℝ) ^ 2 / (4 * ((10 : ℝ) + (k : ℝ) * 1) ^ (2 / (1 / 2 : ℝ)))) = 0 := by
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
    simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ascPochhammer_zero,
      Polynomial.eval_one, Real.one_rpow, Nat.cast_zero, zero_mul, add_zero]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_genWright 1 1, Complex.ofReal_zero, Complex.genWright_eq_tsum_genWrightTerm,
      tsum_eq_zero_of_not_summable ?_]
    refine fun hs ↦ hnot_sum (hs.congr fun _ ↦ ?_)
    congr 1
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; simp
    · rw [← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 10)]; push_cast; ring
  refine ⟨fun k ↦ by split_ifs <;> norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hF2_eq ▸ hpos1, hnot_sum, ?_⟩
  rw [hF2_eq, hrhs0, mul_zero]; exact hpos1.ne'

end SeriesIntegralF2

section SharedPochhammerHelpers

/-- Rewrites a shifted-power series `(b + k * c) ^ (-σ)` into a Pochhammer-ratio series. -/
theorem cpow_tsum_eq_pochhammer_tsum {Θ : ℕ → ℂ} {b c ν σ d : ℂ} {y : ℝ} (fw : ℕ → ℂ)
    (hb : 0 < b.re) (hc0 : c ≠ 0) (hc : 0 ≤ c.re) (hd : d ≠ 0) :
    ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * d)) *
        (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) * fw k) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * d)) *
        (∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          fw k) := by
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hbs_ne : b ^ σ ≠ 0 := cpow_ne_zero_of_ne_zero' hb_ne σ
  have heq : ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * d)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * d)) * b ^ σ := by
    field_simp [cpow_ne_zero_of_ne_zero' two_ne_zero ν, hbs_ne, hd]
  rw [heq, mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [← cpow_pochhammer_ratio_div_cpow_eq hb hc0 hc σ k]; field_simp [hbs_ne]

/-- Coercion from `ℝ` to `ℂ` for Pochhammer-ratio Fox--Wright series when `1 < ξ`. -/
theorem ofReal_pochhammer_series_of_one_lt (Θ : ℕ → ℝ) (ΘC : ℕ → ℂ)
    (hΘ : ∀ k, (Θ k : ℂ) / (k.factorial : ℂ) = ΘC k)
    {μ ξ b c ν y : ℝ} (hb : 0 < b) (hc : 0 < c) (hy : 0 < y) :
    let σ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    (((y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) : ℝ) : ℂ) =
      ((y : ℂ) ^ ((ν : ℂ) + 1 / 2) /
        ((2 : ℂ) ^ (ν : ℂ) * (b : ℂ) ^ foxWrightSigma (μ : ℂ) ξ (ν : ℂ) * (ξ : ℂ))) *
        ∑' k : ℕ, ΘC k *
          (((ascPochhammer ℂ k).eval ((b : ℂ) / (c : ℂ)) /
            (ascPochhammer ℂ k).eval (1 + (b : ℂ) / (c : ℂ))) ^ foxWrightSigma (μ : ℂ) ξ (ν : ℂ)) *
          Complex.genWright 1 1 ![foxWrightSigma (μ : ℂ) ξ (ν : ℂ)] ![2 / ξ]
            ![(ν : ℂ) + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * ((b : ℂ) + (k : ℂ) * (c : ℂ)) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ; simp_rw [foxWrightSigma_ofReal μ ξ ν]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  · rw [Complex.ofReal_div (y ^ (ν + 1 / 2)), Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow hy.le, Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow hb.le]
    dsimp only [σ]; push_cast; rfl
  · refine tsum_congr fun k ↦
      (ofReal_pochhammer_foxWright_term (Θ k) b c σ (2 / ξ) ν _ hb hc k).trans ?_
    rw [hΘ k]; congr 2
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : 0 ≤ b + (k : ℝ) * c)]; push_cast; rfl

/-- Coercion from `ℝ` to `ℂ` for Pochhammer-ratio Fox--Wright series when `ξ = 1`. -/
theorem ofReal_pochhammer_series_one (Θ : ℕ → ℝ) (ΘC : ℕ → ℂ)
    (hΘ : ∀ k, (Θ k : ℂ) / (k.factorial : ℂ) = ΘC k)
    {μ b c ν y : ℝ} (hb : 0 < b) (hc : 0 < c) (hy : 0 < y) :
    let σ := μ + ν + 3 / 2
    (((y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2)) : ℝ) : ℂ) =
      ((y : ℂ) ^ ((ν : ℂ) + 1 / 2) /
        ((2 : ℂ) ^ (ν : ℂ) * (b : ℂ) ^ foxWrightSigma (μ : ℂ) 1 (ν : ℂ))) *
        ∑' k : ℕ, ΘC k *
          (((ascPochhammer ℂ k).eval ((b : ℂ) / (c : ℂ)) /
            (ascPochhammer ℂ k).eval (1 + (b : ℂ) / (c : ℂ))) ^ foxWrightSigma (μ : ℂ) 1 (ν : ℂ)) *
          Complex.genWright 1 1 ![foxWrightSigma (μ : ℂ) 1 (ν : ℂ)] ![2] ![(ν : ℂ) + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * ((b : ℂ) + (k : ℂ) * (c : ℂ)) ^ 2)) := by
  intro σ
  have hsig : foxWrightSigma (μ : ℂ) 1 (ν : ℂ) = (σ : ℂ) := by
    rw [foxWrightSigma_ofReal]; dsimp [σ]; congr 1; ring
  simp_rw [hsig]; rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  · rw [Complex.ofReal_div (y ^ (ν + 1 / 2)), Complex.ofReal_mul, Complex.ofReal_cpow hy.le,
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow hb.le]; push_cast; rfl
  · refine tsum_congr fun k ↦ (ofReal_pochhammer_foxWright_term (Θ k) b c σ 2 ν _ hb hc k).trans ?_
    rw [hΘ k]; congr 1; push_cast; rfl

end SharedPochhammerHelpers

end Papers.arxiv_2205_03161

end
