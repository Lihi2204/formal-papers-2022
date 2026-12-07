module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.TravelingWave
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hyperbolic One-Phase Dark-Soliton Solutions

Formalizes Section 3.2 of `arXiv:2211.12895v2`: the hyperbolic `tanh²` solution of the Weierstrass
first-order ODE and coupled `(u, v)` / Appell systems, the stationary Schrödinger amplitudes
`\widehat{p}_j, \widehat{q}_j`, the explicit two-component dark-soliton solution of the vector
Kundu–Eckhaus and Manakov systems, the coincidence of the repaired and printed phase integrands at
`a = 1`, and a counterexample at `a = 2, α = 1` showing that the `1 / a`-scaled integrand does not
satisfy the PDE, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».hyperbolicPotentialU`, `hyperbolicConstHc1`, `hyperbolicConstHc2`,
  `isWeierstrassODE_hyperbolicPotentialU`, `isUVSystem_hyperbolicPotentialU`: hyperbolic solution
  `u(t)` of the Weierstrass cubic ODE and coupled `(u, v)` system.
* `Papers.«arxiv-2211.12895».hyperbolicSpectralC`, `hyperbolicComponentU`, `hyperbolicWhp`,
  `hyperbolicWhq`, `hyperbolicWhp_mul_hyperbolicWhq`, `hyperbolicWhp_second_deriv`,
  `isReducedLinearODE_hyperbolicWhp`: stationary dark-soliton amplitudes and verification of the
  stationary Schrödinger equations and `IsReducedLinearODE`.
* `Papers.«arxiv-2211.12895».hyperbolicWaveNumberM`, `hyperbolicSol4Phase`, `hyperbolicSol4P`,
  `hyperbolicSol4Q`, `hyperbolicSol4_eq_travelingWave`, `isKunduEckhausSolution_hyperbolicSol4`,
  `isDiagonalReduction_hyperbolicSol4`, `isManakovSolution_hyperbolicSol4`: explicit hyperbolic
  dark-soliton solution of the vector Kundu–Eckhaus PDE and focusing/defocusing involution.
* `Papers.«arxiv-2211.12895».hyperbolicPrintedPhase`, `hyperbolicPrintedP`, `hyperbolicPrintedQ`,
  `hyperbolicPrinted_eq_hyperbolicSol4_of_one`,
  `hyperbolicSol4_printed_integrand_counterexample`: agreement at `a = 1` and genuine
  counterexample at `a = 2, α = 1` for the `1 / a`-scaled phase integrand.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Section 3.2 (unnumbered displays for `u, \widehat{c}_1, \widehat{c}_2`, `\label{whp.tt.th}`,
    `\label{eq.uj.th}`, `\label{sol.4}`): `hyperbolicPotentialU`, `hyperbolicConstHc1`,
    `hyperbolicConstHc2`, `isWeierstrassODE_hyperbolicPotentialU`, `hyperbolicComponentU`,
    `hyperbolicWhp`, `hyperbolicWhq`, `isReducedLinearODE_hyperbolicWhp`, `hyperbolicWaveNumberM`,
    `hyperbolicSol4Phase`, `hyperbolicSol4P`, `hyperbolicSol4Q`,
    `isKunduEckhausSolution_hyperbolicSol4`, `isDiagonalReduction_hyperbolicSol4`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped ComplexConjugate

/-! ### Private calculus helpers for `Real.tanh (a * t)` -/

private theorem hasDerivAt_ofReal_tanh_mul (a t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (Real.tanh (a * τ) : ℂ))
      ((a : ℂ) * (1 - (Real.tanh (a * t) : ℂ) ^ 2)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * τ) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have htanh : HasDerivAt (fun τ : ℝ ↦ Real.tanh (a * τ))
      ((1 / Real.cosh (a * t) ^ 2) * a) t :=
    (Real.hasDerivAt_tanh (a * t)).comp t hlin
  rw [← Real.one_sub_tanh_sq (a * t)] at htanh
  have hc : HasDerivAt (fun τ : ℝ ↦ (Real.tanh (a * τ) : ℂ))
      (((1 - Real.tanh (a * t) ^ 2) * a : ℝ) : ℂ) t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t htanh
  convert hc using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  ring

private theorem contDiff_ofReal_tanh_mul (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun τ : ℝ ↦ (Real.tanh (a * τ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))

private theorem hasDerivAt_cexp_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ ↦ Complex.exp (f τ)) (Complex.exp (f t) * v) t :=
  (Complex.hasDerivAt_exp (f t)).comp t hf

private theorem integral_hasDerivAt_right_cont_real {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hf.continuousAt

private theorem hasDerivAt_fin2 {f₀ f₁ : ℝ → ℂ} {v₀ v₁ : ℂ} {t : ℝ}
    (h0 : HasDerivAt f₀ v₀ t) (h1 : HasDerivAt f₁ v₁ t) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ]) ![v₀, v₁] t := by
  have h := (h0.smul_const (![1, 0] : Fin 2 → ℂ)).add
    (h1.smul_const (![0, 1] : Fin 2 → ℂ))
  convert h using 1
  · ext τ j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp

private theorem dotProduct_fin2 (u v : Fin 2 → ℂ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-! ### Hyperbolic Weierstrass potential and integration constants -/

/-- Hyperbolic Weierstrass potential
`u(t) = a² tanh²(a t) + ((c₁² - 6 c₂ - 6 c₃) - 8 a²) / 12`. -/
noncomputable def hyperbolicPotentialU (a : ℝ) (c₁ c₂ c₃ : ℂ) (t : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * (Real.tanh (a * t) : ℂ) ^ 2 +
    ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) - 8 * (a : ℂ) ^ 2) / 12

theorem hyperbolicPotentialU_def (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    hyperbolicPotentialU a c₁ c₂ c₃ = fun t ↦
      (a : ℂ) ^ 2 * (Real.tanh (a * t) : ℂ) ^ 2 +
        ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) - 8 * (a : ℂ) ^ 2) / 12 := by rfl

@[simp, grind =]
theorem hyperbolicPotentialU_apply (a : ℝ) (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    hyperbolicPotentialU a c₁ c₂ c₃ t =
      (a : ℂ) ^ 2 * (Real.tanh (a * t) : ℂ) ^ 2 +
        ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) - 8 * (a : ℂ) ^ 2) / 12 := by rfl

/-- First Weierstrass integration constant
`ĉ₁ = ((c₁² - 6 c₂ - 6 c₃)² - 16 a⁴) / 24` for `hyperbolicPotentialU`. -/
noncomputable def hyperbolicConstHc1 (a : ℝ) (c₁ c₂ c₃ : ℂ) : ℂ :=
  ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) ^ 2 - 16 * (a : ℂ) ^ 4) / 24

theorem hyperbolicConstHc1_def (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    hyperbolicConstHc1 a c₁ c₂ c₃ =
      ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) ^ 2 - 16 * (a : ℂ) ^ 4) / 24 := by rfl

@[simp, grind =]
theorem hyperbolicConstHc1_apply (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    hyperbolicConstHc1 a c₁ c₂ c₃ =
      ((c₁ ^ 2 - 6 * c₂ - 6 * c₃) ^ 2 - 16 * (a : ℂ) ^ 4) / 24 := by rfl

/-- Second Weierstrass integration constant
`ĉ₂ = (4 a² + (c₁² - 6 c₂ - 6 c₃))² (8 a² - (c₁² - 6 c₂ - 6 c₃)) / 432`
for `hyperbolicPotentialU`. -/
noncomputable def hyperbolicConstHc2 (a : ℝ) (c₁ c₂ c₃ : ℂ) : ℂ :=
  (4 * (a : ℂ) ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) ^ 2 *
    (8 * (a : ℂ) ^ 2 - (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) / 432

theorem hyperbolicConstHc2_def (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    hyperbolicConstHc2 a c₁ c₂ c₃ =
      (4 * (a : ℂ) ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) ^ 2 *
        (8 * (a : ℂ) ^ 2 - (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) / 432 := by rfl

@[simp, grind =]
theorem hyperbolicConstHc2_apply (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    hyperbolicConstHc2 a c₁ c₂ c₃ =
      (4 * (a : ℂ) ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) ^ 2 *
        (8 * (a : ℂ) ^ 2 - (c₁ ^ 2 - 6 * c₂ - 6 * c₃)) / 432 := by rfl

private theorem hasDerivAt_hyperbolicPotentialU (a : ℝ) (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    HasDerivAt (hyperbolicPotentialU a c₁ c₂ c₃)
      (2 * (a : ℂ) ^ 3 * (Real.tanh (a * t) : ℂ) *
        (1 - (Real.tanh (a * t) : ℂ) ^ 2)) t := by
  rw [hyperbolicPotentialU_def]
  have hsq : HasDerivAt (fun τ : ℝ ↦ (Real.tanh (a * τ) : ℂ) ^ 2)
      (2 * (Real.tanh (a * t) : ℂ) ^ (2 - 1) *
        ((a : ℂ) * (1 - (Real.tanh (a * t) : ℂ) ^ 2))) t :=
    (hasDerivAt_ofReal_tanh_mul a t).pow 2
  convert (hsq.const_mul ((a : ℂ) ^ 2)).add_const
    (((c₁ ^ 2 - 6 * c₂ - 6 * c₃) - 8 * (a : ℂ) ^ 2) / 12) using 1
  ring

/-- The hyperbolic potential `hyperbolicPotentialU a c₁ c₂ c₃` satisfies the first-order
Weierstrass cubic ODE with integration constants `hyperbolicConstHc1` and `hyperbolicConstHc2`. -/
theorem isWeierstrassODE_hyperbolicPotentialU (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    IsWeierstrassODE c₁ c₂ c₃
      (hyperbolicConstHc1 a c₁ c₂ c₃)
      (hyperbolicConstHc2 a c₁ c₂ c₃)
      (hyperbolicPotentialU a c₁ c₂ c₃) := by
  rw [isWeierstrassODE_def]
  refine ⟨fun t ↦ (hasDerivAt_hyperbolicPotentialU a c₁ c₂ c₃ t).differentiableAt, fun t ↦ ?_⟩
  rw [(hasDerivAt_hyperbolicPotentialU a c₁ c₂ c₃ t).deriv,
    hyperbolicPotentialU_apply, hyperbolicConstHc1_apply, hyperbolicConstHc2_apply]
  ring

/-- Together with constant `v(t) = (c₃ - c₂) / 2`, `hyperbolicPotentialU a c₁ c₂ c₃` solves the
coupled third-order `(u, v)` system `IsUVSystem c₁ c₂ c₃`. -/
theorem isUVSystem_hyperbolicPotentialU (a : ℝ) (c₁ c₂ c₃ : ℂ) :
    IsUVSystem c₁ c₂ c₃ (hyperbolicPotentialU a c₁ c₂ c₃) (fun _ ↦ (c₃ - c₂) / 2) := by
  rw [isUVSystem_def]
  have hT := contDiff_ofReal_tanh_mul a (n := 3)
  have hu_cd : ContDiff ℝ 3 (hyperbolicPotentialU a c₁ c₂ c₃) := by
    rw [hyperbolicPotentialU_def]
    exact (contDiff_const.mul (hT.pow 2)).add contDiff_const
  refine ⟨hu_cd, contDiff_const, fun t ↦ ?_⟩
  let T : ℝ → ℂ := fun τ ↦ (Real.tanh (a * τ) : ℂ)
  have hdu : deriv (hyperbolicPotentialU a c₁ c₂ c₃) =
      fun τ ↦ 2 * (a : ℂ) ^ 3 * T τ * (1 - T τ ^ 2) :=
    funext fun τ ↦ (hasDerivAt_hyperbolicPotentialU a c₁ c₂ c₃ τ).deriv
  have hd2_at : ∀ τ, HasDerivAt (fun x ↦ 2 * (a : ℂ) ^ 3 * T x * (1 - T x ^ 2))
      (2 * (a : ℂ) ^ 4 * (1 - T τ ^ 2) * (1 - 3 * T τ ^ 2)) τ := fun τ ↦ by
    have h1 := hasDerivAt_ofReal_tanh_mul a τ
    have hpoly : (fun x ↦ 2 * (a : ℂ) ^ 3 * T x * (1 - T x ^ 2)) =
        (fun x ↦ 2 * (a : ℂ) ^ 3 * T x - 2 * (a : ℂ) ^ 3 * T x ^ 3) := by
      ext x; ring
    rw [hpoly]
    convert (h1.const_mul (2 * (a : ℂ) ^ 3)).sub
      ((h1.pow 3).const_mul (2 * (a : ℂ) ^ 3)) using 1
    dsimp only [T]
    ring
  have hddu : deriv (deriv (hyperbolicPotentialU a c₁ c₂ c₃)) =
      fun τ ↦ 2 * (a : ℂ) ^ 4 * (1 - T τ ^ 2) * (1 - 3 * T τ ^ 2) := by
    rw [hdu]
    exact funext fun τ ↦ (hd2_at τ).deriv
  have hd3_at : HasDerivAt (fun τ ↦ 2 * (a : ℂ) ^ 4 * (1 - T τ ^ 2) * (1 - 3 * T τ ^ 2))
      ((a : ℂ) ^ 5 * (-16 * T t + 40 * T t ^ 3 - 24 * T t ^ 5)) t := by
    have h1 := hasDerivAt_ofReal_tanh_mul a t
    have hpoly : (fun τ ↦ 2 * (a : ℂ) ^ 4 * (1 - T τ ^ 2) * (1 - 3 * T τ ^ 2)) =
        (fun τ ↦ 2 * (a : ℂ) ^ 4 - 8 * (a : ℂ) ^ 4 * T τ ^ 2 +
          6 * (a : ℂ) ^ 4 * T τ ^ 4) := by
      ext τ; ring
    rw [hpoly]
    convert (((h1.pow 2).const_mul (8 * (a : ℂ) ^ 4)).const_sub (2 * (a : ℂ) ^ 4)).add
      ((h1.pow 4).const_mul (6 * (a : ℂ) ^ 4)) using 1
    dsimp only [T]
    ring
  have hdv : deriv (fun _ : ℝ ↦ (c₃ - c₂) / 2) = fun _ ↦ 0 :=
    funext fun _ ↦ deriv_const _ _
  have hddv : deriv (deriv (deriv (fun _ : ℝ ↦ (c₃ - c₂) / 2))) t = 0 := by
    simp [hdv]
  have hd3 : deriv (deriv (deriv (hyperbolicPotentialU a c₁ c₂ c₃))) t =
      (a : ℂ) ^ 5 * (-16 * T t + 40 * T t ^ 3 - 24 * T t ^ 5) := by
    rw [hddu]
    exact hd3_at.deriv
  have hd1 : deriv (hyperbolicPotentialU a c₁ c₂ c₃) t =
      2 * (a : ℂ) ^ 3 * T t * (1 - T t ^ 2) := congrFun hdu t
  have dv1 : deriv (fun _ : ℝ ↦ (c₃ - c₂) / 2) t = 0 := congrFun hdv t
  dsimp only
  rw [hd3, hd1, dv1, hddv, hyperbolicPotentialU_apply]
  dsimp only [T]
  constructor <;> ring

/-! ### Stationary Schrödinger equations and amplitudes -/

/-- Spectral constant `c_{j+1} = (c₁² - 8 a² - 12 k_j²) / 12` parameterized by `a, c₁, k_j`. -/
noncomputable def hyperbolicSpectralC (a c₁ k_j : ℝ) : ℂ :=
  ((c₁ : ℂ) ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * (k_j : ℂ) ^ 2) / 12

theorem hyperbolicSpectralC_def (a c₁ k_j : ℝ) :
    hyperbolicSpectralC a c₁ k_j =
      ((c₁ : ℂ) ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * (k_j : ℂ) ^ 2) / 12 := by rfl

@[simp, grind =]
theorem hyperbolicSpectralC_apply (a c₁ k_j : ℝ) :
    hyperbolicSpectralC a c₁ k_j =
      ((c₁ : ℂ) ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * (k_j : ℂ) ^ 2) / 12 := by rfl

/-- Component intensity `u_j(t) = (a² / 2) tanh²(a t) + (c₁² - 8 a² - 12 c_{j+1}) / 24`. -/
noncomputable def hyperbolicComponentU (a : ℝ) (c₁ c_next : ℂ) (t : ℝ) : ℂ :=
  ((a : ℂ) ^ 2 / 2) * (Real.tanh (a * t) : ℂ) ^ 2 +
    (c₁ ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * c_next) / 24

theorem hyperbolicComponentU_def (a : ℝ) (c₁ c_next : ℂ) :
    hyperbolicComponentU a c₁ c_next = fun t ↦
      ((a : ℂ) ^ 2 / 2) * (Real.tanh (a * t) : ℂ) ^ 2 +
        (c₁ ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * c_next) / 24 := by rfl

@[simp, grind =]
theorem hyperbolicComponentU_apply (a : ℝ) (c₁ c_next : ℂ) (t : ℝ) :
    hyperbolicComponentU a c₁ c_next t =
      ((a : ℂ) ^ 2 / 2) * (Real.tanh (a * t) : ℂ) ^ 2 +
        (c₁ ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * c_next) / 24 := by rfl

/-- Stationary dark-soliton amplitude
`whp_j(t) = (1 / √2) (k_j + i a tanh(a t)) exp(i k_j t)`. -/
noncomputable def hyperbolicWhp (a k_j : ℝ) (t : ℝ) : ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) *
    ((k_j : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
    Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ))

theorem hyperbolicWhp_def (a k_j : ℝ) :
    hyperbolicWhp a k_j = fun t ↦
      (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =]
theorem hyperbolicWhp_apply (a k_j : ℝ) (t : ℝ) :
    hyperbolicWhp a k_j t =
      (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ)) := by rfl

/-- Conjugate stationary dark-soliton amplitude
`whq_j(t) = (1 / √2) (k_j - i a tanh(a t)) exp(-i k_j t)`. -/
noncomputable def hyperbolicWhq (a k_j : ℝ) (t : ℝ) : ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) *
    ((k_j : ℂ) - Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
    Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ))

theorem hyperbolicWhq_def (a k_j : ℝ) :
    hyperbolicWhq a k_j = fun t ↦
      (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) - Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =]
theorem hyperbolicWhq_apply (a k_j : ℝ) (t : ℝ) :
    hyperbolicWhq a k_j t =
      (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) - Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)) := by rfl

/-- Complex conjugation relates `hyperbolicWhq` and `hyperbolicWhp` by `whq_j = star whp_j`. -/
theorem hyperbolicWhq_eq_star_hyperbolicWhp (a k_j t : ℝ) :
    hyperbolicWhq a k_j t = star (hyperbolicWhp a k_j t) := by
  rw [hyperbolicWhq_apply, hyperbolicWhp_apply]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
  have hexp : star (Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
    congr 1
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [star_mul, star_add, star_div₀, star_one, hsqrt, hexp, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Product identity `whp_j(t) whq_j(t) = u_j(t)` for the hyperbolic stationary amplitudes. -/
theorem hyperbolicWhp_mul_hyperbolicWhq (a c₁ k_j t : ℝ) :
    hyperbolicWhp a k_j t * hyperbolicWhq a k_j t =
      hyperbolicComponentU a (c₁ : ℂ) (hyperbolicSpectralC a c₁ k_j) t := by
  rw [hyperbolicWhp_apply, hyperbolicWhq_apply, hyperbolicComponentU_apply,
    hyperbolicSpectralC_apply]
  have hexp :
      Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have harg : Complex.I * (k_j : ℂ) * (t : ℂ) +
        -Complex.I * (k_j : ℂ) * (t : ℂ) = 0 := by ring
    rw [harg, Complex.exp_zero]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ)) *
      ((1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) - Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)))
        = (1 / (Real.sqrt 2 : ℂ) ^ 2) *
            (((k_j : ℂ) ^ 2 - Complex.I ^ 2 * (a : ℂ) ^ 2 *
              (Real.tanh (a * t) : ℂ) ^ 2) *
              (Complex.exp (Complex.I * (k_j : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (k_j : ℂ) * (t : ℂ)))) := by ring
    _ = ((a : ℂ) ^ 2 / 2) * (Real.tanh (a * t) : ℂ) ^ 2 +
          ((c₁ : ℂ) ^ 2 - 8 * (a : ℂ) ^ 2 -
            12 * (((c₁ : ℂ) ^ 2 - 8 * (a : ℂ) ^ 2 - 12 * (k_j : ℂ) ^ 2) / 12)) / 24 := by
        rw [hsqrt2_sq, hI2, hexp]
        ring

private theorem hyperbolicWh_calc (a k_j : ℝ) (s : ℂ) (hs : s ^ 2 = 1) :
    let g : ℝ → ℂ := fun t ↦
      (1 / (Real.sqrt 2 : ℂ)) *
        ((k_j : ℂ) + s * Complex.I * (a : ℂ) * (Real.tanh (a * t) : ℂ)) *
        Complex.exp (s * Complex.I * (k_j : ℂ) * (t : ℂ))
    ContDiff ℝ 2 g ∧
    (∀ t,
      deriv g t =
        (1 / (Real.sqrt 2 : ℂ)) *
          (s * Complex.I * ((a : ℂ) ^ 2 * (1 - (Real.tanh (a * t) : ℂ) ^ 2) + (k_j : ℂ) ^ 2) -
            (a : ℂ) * (k_j : ℂ) * (Real.tanh (a * t) : ℂ)) *
          Complex.exp (s * Complex.I * (k_j : ℂ) * (t : ℂ))) ∧
    (∀ t,
      deriv (deriv g) t =
        (2 * (a : ℂ) ^ 2 * (Real.tanh (a * t) : ℂ) ^ 2 - 2 * (a : ℂ) ^ 2 - (k_j : ℂ) ^ 2) *
          g t) := by
  intro g
  let T : ℝ → ℂ := fun τ ↦ (Real.tanh (a * τ) : ℂ)
  let E : ℝ → ℂ := fun τ ↦ Complex.exp (s * Complex.I * (k_j : ℂ) * (τ : ℂ))
  have hT_cd : ContDiff ℝ 2 T := contDiff_ofReal_tanh_mul a
  have hlin_cd : ContDiff ℝ 2 (fun τ : ℝ ↦ s * Complex.I * (k_j : ℂ) * (τ : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hE_cd : ContDiff ℝ 2 E := Complex.contDiff_exp.comp hlin_cd
  have hg_cd : ContDiff ℝ 2 g :=
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul hT_cd))).mul hE_cd
  have hE_deriv : ∀ τ, HasDerivAt E (E τ * (s * Complex.I * (k_j : ℂ))) τ := fun τ ↦ by
    have ht1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)
    have harg : HasDerivAt (fun x : ℝ ↦ s * Complex.I * (k_j : ℂ) * (x : ℂ))
        (s * Complex.I * (k_j : ℂ)) τ := by
      simpa using ht1.const_mul (s * Complex.I * (k_j : ℂ))
    exact hasDerivAt_cexp_comp harg
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hg_deriv : ∀ τ,
      HasDerivAt g
        ((1 / (Real.sqrt 2 : ℂ)) *
          (s * Complex.I * ((a : ℂ) ^ 2 * (1 - T τ ^ 2) + (k_j : ℂ) ^ 2) -
            (a : ℂ) * (k_j : ℂ) * T τ) * E τ) τ := fun τ ↦ by
    have hA : HasDerivAt
        (fun x ↦ (1 / (Real.sqrt 2 : ℂ)) * ((k_j : ℂ) + s * Complex.I * (a : ℂ) * T x))
        ((1 / (Real.sqrt 2 : ℂ)) *
          (s * Complex.I * (a : ℂ) * ((a : ℂ) * (1 - T τ ^ 2)))) τ := by
      have h1 := ((hasDerivAt_ofReal_tanh_mul a τ).const_mul (s * Complex.I * (a : ℂ))).const_add
        (k_j : ℂ)
      exact h1.const_mul (1 / (Real.sqrt 2 : ℂ))
    convert hA.mul (hE_deriv τ) using 1
    ring_nf
    simp only [hI2, hs]
    ring
  have hdg_eq : deriv g = fun τ ↦
      (1 / (Real.sqrt 2 : ℂ)) *
        (s * Complex.I * ((a : ℂ) ^ 2 * (1 - T τ ^ 2) + (k_j : ℂ) ^ 2) -
          (a : ℂ) * (k_j : ℂ) * T τ) * E τ :=
    funext fun τ ↦ (hg_deriv τ).deriv
  refine ⟨hg_cd, fun t ↦ congrFun hdg_eq t, fun t ↦ ?_⟩
  have hB : HasDerivAt
      (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
        (s * Complex.I * ((a : ℂ) ^ 2 * (1 - T τ ^ 2) + (k_j : ℂ) ^ 2) -
          (a : ℂ) * (k_j : ℂ) * T τ))
      ((1 / (Real.sqrt 2 : ℂ)) *
        (s * Complex.I * ((a : ℂ) ^ 2 * (-2 * T t * ((a : ℂ) * (1 - T t ^ 2)))) -
          (a : ℂ) * (k_j : ℂ) * ((a : ℂ) * (1 - T t ^ 2)))) t := by
    have h1 := hasDerivAt_ofReal_tanh_mul a t
    have hsq : HasDerivAt (fun τ ↦ 1 - T τ ^ 2)
        (-2 * T t * ((a : ℂ) * (1 - T t ^ 2))) t := by
      convert (h1.pow 2).const_sub 1 using 1
      dsimp only [T]
      ring
    have hsub := (((hsq.const_mul ((a : ℂ) ^ 2)).add_const ((k_j : ℂ) ^ 2)).const_mul
      (s * Complex.I)).sub (h1.const_mul ((a : ℂ) * (k_j : ℂ)))
    exact hsub.const_mul (1 / (Real.sqrt 2 : ℂ))
  have h2 : HasDerivAt
      (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
        (s * Complex.I * ((a : ℂ) ^ 2 * (1 - T τ ^ 2) + (k_j : ℂ) ^ 2) -
          (a : ℂ) * (k_j : ℂ) * T τ) * E τ)
      ((1 / (Real.sqrt 2 : ℂ)) *
          (s * Complex.I * ((a : ℂ) ^ 2 * (-2 * T t * ((a : ℂ) * (1 - T t ^ 2)))) -
            (a : ℂ) * (k_j : ℂ) * ((a : ℂ) * (1 - T t ^ 2))) * E t +
        (1 / (Real.sqrt 2 : ℂ)) *
          (s * Complex.I * ((a : ℂ) ^ 2 * (1 - T t ^ 2) + (k_j : ℂ) ^ 2) -
            (a : ℂ) * (k_j : ℂ) * T t) * (E t * (s * Complex.I * (k_j : ℂ)))) t :=
    hB.mul (hE_deriv t)
  rw [hdg_eq, h2.deriv]
  dsimp only [g, T, E]
  ring_nf
  simp only [hI2, hs]
  ring

/-- Both `hyperbolicWhp a k_j` and `hyperbolicWhq a k_j` satisfy the hyperbolic stationary
Schrödinger second-order ODE. -/
theorem hyperbolicWhp_second_deriv (a c₁ k_j t : ℝ) :
    let c_next := hyperbolicSpectralC a c₁ k_j
    let κ := 2 * (a : ℂ) ^ 2 * (Real.tanh (a * t) : ℂ) ^ 2 -
      4 * (a : ℂ) ^ 2 / 3 - (c₁ : ℂ) ^ 2 / 12 + c_next
    deriv (deriv (hyperbolicWhp a k_j)) t = κ * hyperbolicWhp a k_j t ∧
    deriv (deriv (hyperbolicWhq a k_j)) t = κ * hyperbolicWhq a k_j t := by
  have hp := (hyperbolicWh_calc a k_j 1 (by norm_num)).2.2 t
  have hq := (hyperbolicWh_calc a k_j (-1) (by norm_num)).2.2 t
  have hp_eq : (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k_j : ℂ) + 1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (1 * Complex.I * (k_j : ℂ) * (τ : ℂ))) = hyperbolicWhp a k_j := by
    ext τ; rw [hyperbolicWhp_apply]; simp only [one_mul]
  have hq_eq : (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k_j : ℂ) + -1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (-1 * Complex.I * (k_j : ℂ) * (τ : ℂ))) = hyperbolicWhq a k_j := by
    ext τ; rw [hyperbolicWhq_apply]; simp only [neg_one_mul]; ring_nf
  rw [hp_eq] at hp
  rw [hq_eq] at hq
  dsimp only
  rw [hp, hq, hyperbolicSpectralC_apply]
  constructor <;> ring

/-- The hyperbolic amplitude quadruple `(hyperbolicWhp a k₁, hyperbolicWhp a k₂,
hyperbolicWhq a k₁, hyperbolicWhq a k₂)` solves `IsReducedLinearODE`. -/
theorem isReducedLinearODE_hyperbolicWhp (a c₁ k₁ k₂ : ℝ) :
    IsReducedLinearODE (c₁ : ℂ)
      (hyperbolicSpectralC a c₁ k₁)
      (hyperbolicSpectralC a c₁ k₂)
      (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
      (hyperbolicWhq a k₁) (hyperbolicWhq a k₂) := by
  rw [isReducedLinearODE_def]
  have hp1_cd := (hyperbolicWh_calc a k₁ 1 (by norm_num)).1
  have hp2_cd := (hyperbolicWh_calc a k₂ 1 (by norm_num)).1
  have hq1_cd := (hyperbolicWh_calc a k₁ (-1) (by norm_num)).1
  have hq2_cd := (hyperbolicWh_calc a k₂ (-1) (by norm_num)).1
  have heq_p : ∀ k : ℝ, (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k : ℂ) + 1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (1 * Complex.I * (k : ℂ) * (τ : ℂ))) = hyperbolicWhp a k := by
    intro k; ext τ; rw [hyperbolicWhp_apply]; simp only [one_mul]
  have heq_q : ∀ k : ℝ, (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k : ℂ) + -1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (-1 * Complex.I * (k : ℂ) * (τ : ℂ))) = hyperbolicWhq a k := by
    intro k; ext τ; rw [hyperbolicWhq_apply]; simp only [neg_one_mul]; ring_nf
  rw [heq_p k₁] at hp1_cd
  rw [heq_p k₂] at hp2_cd
  rw [heq_q k₁] at hq1_cd
  rw [heq_q k₂] at hq2_cd
  refine ⟨hp1_cd, hp2_cd, hq1_cd, hq2_cd, fun t ↦ ?_⟩
  obtain ⟨hp1_2, hq1_2⟩ := hyperbolicWhp_second_deriv a c₁ k₁ t
  obtain ⟨hp2_2, hq2_2⟩ := hyperbolicWhp_second_deriv a c₁ k₂ t
  dsimp only at hp1_2 hq1_2 hp2_2 hq2_2 ⊢
  rw [hp1_2, hp2_2, hq1_2, hq2_2,
    hyperbolicWhp_mul_hyperbolicWhq a c₁ k₁ t,
    hyperbolicWhp_mul_hyperbolicWhq a c₁ k₂ t]
  simp only [hyperbolicComponentU_apply, hyperbolicSpectralC_apply]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Explicit hyperbolic dark-soliton solution -/

/-- Propagation constant
`m_j = -2 a² - (c₁ + 2 k_j)² / 4 - k₁² - k₂² - α (k₁ + k₂) (a² + k₁² - k₁ k₂ + k₂²)`
for the hyperbolic dark-soliton phase. -/
noncomputable def hyperbolicWaveNumberM (a c₁ k₁ k₂ α k_j : ℝ) : ℝ :=
  -2 * a ^ 2 - (c₁ + 2 * k_j) ^ 2 / 4 - k₁ ^ 2 - k₂ ^ 2 -
    α * (k₁ + k₂) * (a ^ 2 + k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2)

theorem hyperbolicWaveNumberM_def (a c₁ k₁ k₂ α k_j : ℝ) :
    hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j =
      -2 * a ^ 2 - (c₁ + 2 * k_j) ^ 2 / 4 - k₁ ^ 2 - k₂ ^ 2 -
        α * (k₁ + k₂) * (a ^ 2 + k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2) := by rfl

@[simp, grind =]
theorem hyperbolicWaveNumberM_apply (a c₁ k₁ k₂ α k_j : ℝ) :
    hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j =
      -2 * a ^ 2 - (c₁ + 2 * k_j) ^ 2 / 4 - k₁ ^ 2 - k₂ ^ 2 -
        α * (k₁ + k₂) * (a ^ 2 + k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2) := by rfl

/-- Nonlinear phase angle
`θ_j(t, z₁) = (c₁ / 2 + k_j) t + m_j z₁ + α ∫₀^{t - c₁ z₁} (a² tanh²(a τ) + (k₁² + k₂²) / 2) dτ`
for the hyperbolic dark-soliton solution. -/
noncomputable def hyperbolicSol4Phase (a c₁ k₁ k₂ α k_j t z₁ : ℝ) : ℝ :=
  (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2)

theorem hyperbolicSol4Phase_def (a c₁ k₁ k₂ α k_j : ℝ) :
    hyperbolicSol4Phase a c₁ k₁ k₂ α k_j = fun t z₁ ↦
      (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁),
          (a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2) := by rfl

@[simp, grind =]
theorem hyperbolicSol4Phase_apply (a c₁ k₁ k₂ α k_j t z₁ : ℝ) :
    hyperbolicSol4Phase a c₁ k₁ k₂ α k_j t z₁ =
      (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁),
          (a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2) := by rfl

/-- First two-component hyperbolic dark-soliton field `p(t, z₁)`. -/
noncomputable def hyperbolicSol4P (a c₁ k₁ k₂ α : ℝ) (t z₁ : ℝ) : Fin 2 → ℂ :=
  let T := t - c₁ * z₁
  ![(1 / (Real.sqrt 2 : ℂ)) * ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
      Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₁ t z₁ : ℂ)),
    (1 / (Real.sqrt 2 : ℂ)) * ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
      Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₂ t z₁ : ℂ))]

/-- Second two-component hyperbolic dark-soliton field `q(t, z₁) = star (p(t, z₁))`. -/
noncomputable def hyperbolicSol4Q (a c₁ k₁ k₂ α : ℝ) (t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ star (hyperbolicSol4P a c₁ k₁ k₂ α t z₁ j)

theorem hyperbolicSol4P_def (a c₁ k₁ k₂ α t z₁ : ℝ) :
    hyperbolicSol4P a c₁ k₁ k₂ α t z₁ =
      let T := t - c₁ * z₁
      ![(1 / (Real.sqrt 2 : ℂ)) * ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₁ t z₁ : ℂ)),
        (1 / (Real.sqrt 2 : ℂ)) * ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₂ t z₁ : ℂ))] := by rfl

@[simp, grind =]
theorem hyperbolicSol4P_apply (a c₁ k₁ k₂ α t z₁ : ℝ) (j : Fin 2) :
    hyperbolicSol4P a c₁ k₁ k₂ α t z₁ j =
      if j = 0 then
        (1 / (Real.sqrt 2 : ℂ)) *
          ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z₁)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₁ t z₁ : ℂ))
      else
        (1 / (Real.sqrt 2 : ℂ)) *
          ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z₁)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₂ t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem hyperbolicSol4Q_def (a c₁ k₁ k₂ α t z₁ : ℝ) :
    hyperbolicSol4Q a c₁ k₁ k₂ α t z₁ =
      fun j ↦ star (hyperbolicSol4P a c₁ k₁ k₂ α t z₁ j) := by rfl

@[simp, grind =]
theorem hyperbolicSol4Q_apply (a c₁ k₁ k₂ α t z₁ : ℝ) (j : Fin 2) :
    hyperbolicSol4Q a c₁ k₁ k₂ α t z₁ j = star (hyperbolicSol4P a c₁ k₁ k₂ α t z₁ j) := by rfl

private theorem hyperbolic_wronskian_zero (a k_j : ℝ) :
    deriv (hyperbolicWhp a k_j) 0 * hyperbolicWhq a k_j 0 -
      hyperbolicWhp a k_j 0 * deriv (hyperbolicWhq a k_j) 0 =
        Complex.I * (k_j : ℂ) * ((a : ℂ) ^ 2 + (k_j : ℂ) ^ 2) := by
  have hp_d := (hyperbolicWh_calc a k_j 1 (by norm_num)).2.1 0
  have hq_d := (hyperbolicWh_calc a k_j (-1) (by norm_num)).2.1 0
  have heq_p : (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k_j : ℂ) + 1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (1 * Complex.I * (k_j : ℂ) * (τ : ℂ))) = hyperbolicWhp a k_j := by
    ext τ; rw [hyperbolicWhp_apply]; simp only [one_mul]
  have heq_q : (fun τ ↦ (1 / (Real.sqrt 2 : ℂ)) *
      ((k_j : ℂ) + -1 * Complex.I * (a : ℂ) * (Real.tanh (a * τ) : ℂ)) *
      Complex.exp (-1 * Complex.I * (k_j : ℂ) * (τ : ℂ))) = hyperbolicWhq a k_j := by
    ext τ; rw [hyperbolicWhq_apply]; simp only [neg_one_mul]; ring_nf
  rw [heq_p] at hp_d
  rw [heq_q] at hq_d
  rw [hp_d, hq_d, hyperbolicWhp_apply, hyperbolicWhq_apply]
  simp only [mul_zero, Real.tanh_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, zero_pow
    (by norm_num : 2 ≠ 0), sub_zero, add_zero]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  rw [hsqrt2_sq]
  ring

/-- Exact identification of `(hyperbolicSol4P, hyperbolicSol4Q)` with the traveling-wave gauge
potentials `(travelingWaveP, travelingWaveQ)` generated by `hyperbolicWhp` and `hyperbolicWhq`. -/
theorem hyperbolicSol4_eq_travelingWave (a c₁ k₁ k₂ α : ℝ) :
    let c₂ := hyperbolicSpectralC a c₁ k₁
    let c₃ := hyperbolicSpectralC a c₁ k₂
    hyperbolicSol4P a c₁ k₁ k₂ α =
      travelingWaveP c₁ c₂ c₃ (α : ℂ)
        (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
        (hyperbolicWhq a k₁) (hyperbolicWhq a k₂) ∧
    hyperbolicSol4Q a c₁ k₁ k₂ α =
      travelingWaveQ c₁ c₂ c₃ (α : ℂ)
        (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
        (hyperbolicWhq a k₁) (hyperbolicWhq a k₂) := by
  intro c₂ c₃
  let S : ℝ → ℂ := fun τ ↦
    hyperbolicWhp a k₁ τ * hyperbolicWhq a k₁ τ +
      hyperbolicWhp a k₂ τ * hyperbolicWhq a k₂ τ
  let Sr : ℝ → ℝ := fun τ ↦ a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2
  have hS_eq : ∀ τ, S τ = (Sr τ : ℂ) := fun τ ↦ by
    dsimp only [S, Sr]
    rw [hyperbolicWhp_mul_hyperbolicWhq a c₁ k₁ τ,
      hyperbolicWhp_mul_hyperbolicWhq a c₁ k₂ τ]
    simp only [hyperbolicComponentU_apply, hyperbolicSpectralC_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  have hIS_eq : ∀ T : ℝ, ∫ τ in (0 : ℝ)..T, S τ = Complex.ofReal (∫ τ in (0 : ℝ)..T, Sr τ) :=
    fun T ↦ by
      simp_rw [hS_eq]
      exact intervalIntegral.integral_ofReal
  let Wtot :=
    deriv (hyperbolicWhp a k₁) 0 * hyperbolicWhq a k₁ 0 -
      hyperbolicWhp a k₁ 0 * deriv (hyperbolicWhq a k₁) 0 +
      (deriv (hyperbolicWhp a k₂) 0 * hyperbolicWhq a k₂ 0 -
        hyperbolicWhp a k₂ 0 * deriv (hyperbolicWhq a k₂) 0)
  have hWtot : Wtot =
      Complex.I * ((k₁ : ℂ) + (k₂ : ℂ)) *
        ((a : ℂ) ^ 2 + (k₁ : ℂ) ^ 2 - (k₁ : ℂ) * (k₂ : ℂ) + (k₂ : ℂ) ^ 2) := by
    dsimp only [Wtot]
    rw [hyperbolic_wronskian_zero a k₁, hyperbolic_wronskian_zero a k₂]
    ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hphase1 : ∀ t z : ℝ,
      (hyperbolicSol4Phase a c₁ k₁ k₂ α k₁ t z : ℂ) =
        (k₁ : ℂ) * ((t - c₁ * z : ℝ) : ℂ) +
          travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z := fun t z ↦ by
    rw [hyperbolicSol4Phase_apply, hyperbolicWaveNumberM_apply, travelingWavePhase_apply,
      hIS_eq (t - c₁ * z), hWtot]
    dsimp only [c₂, c₃, Sr]
    rw [hyperbolicSpectralC_apply, hyperbolicSpectralC_apply]
    generalize ∫ τ in (0 : ℝ)..(t - c₁ * z),
      (a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2) = Iv
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring_nf
    simp only [hI2]
    ring
  have hphase2 : ∀ t z : ℝ,
      (hyperbolicSol4Phase a c₁ k₁ k₂ α k₂ t z : ℂ) =
        (k₂ : ℂ) * ((t - c₁ * z : ℝ) : ℂ) +
          travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z := fun t z ↦ by
    rw [hyperbolicSol4Phase_apply, hyperbolicWaveNumberM_apply, travelingWavePhase_apply,
      hIS_eq (t - c₁ * z), hWtot]
    dsimp only [c₂, c₃, Sr]
    rw [hyperbolicSpectralC_apply, hyperbolicSpectralC_apply]
    generalize ∫ τ in (0 : ℝ)..(t - c₁ * z),
      (a ^ 2 * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / 2) = Iv
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring_nf
    simp only [hI2]
    ring
  have hp_eq : hyperbolicSol4P a c₁ k₁ k₂ α =
      travelingWaveP c₁ c₂ c₃ (α : ℂ)
        (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
        (hyperbolicWhq a k₁) (hyperbolicWhq a k₂) := by
    ext t z j
    rw [hyperbolicSol4P_def, travelingWaveP_def]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      change (1 / (Real.sqrt 2 : ℂ)) *
          ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₁ t z : ℂ)) =
        hyperbolicWhp a k₁ (t - c₁ * z) *
          Complex.exp (Complex.I * travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z)
      rw [hyperbolicWhp_apply, hphase1 t z, mul_add Complex.I, Complex.exp_add,
        ← mul_assoc Complex.I]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      change (1 / (Real.sqrt 2 : ℂ)) *
          ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicSol4Phase a c₁ k₁ k₂ α k₂ t z : ℂ)) =
        hyperbolicWhp a k₂ (t - c₁ * z) *
          Complex.exp (Complex.I * travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z)
      rw [hyperbolicWhp_apply, hphase2 t z, mul_add Complex.I, Complex.exp_add,
        ← mul_assoc Complex.I]
      ring
  refine ⟨hp_eq, ?_⟩
  have hdiag : IsDiagonalReduction 1 1
      (travelingWaveP c₁ c₂ c₃ (α : ℂ)
        (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
        (hyperbolicWhq a k₁) (hyperbolicWhq a k₂))
      (travelingWaveQ c₁ c₂ c₃ (α : ℂ)
        (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
        (hyperbolicWhq a k₁) (hyperbolicWhq a k₂)) := by
    have hode := isReducedLinearODE_hyperbolicWhp a c₁ k₁ k₂
    rw [isReducedLinearODE_def] at hode
    apply isDiagonalReduction_travelingWave 1 1 c₁ c₂ c₃ (α : ℂ)
    · exact hode.1.differentiable (by norm_num) 0
    · exact hode.2.1.differentiable (by norm_num) 0
    · dsimp only [c₂]; rw [hyperbolicSpectralC_apply]; simp
    · dsimp only [c₃]; rw [hyperbolicSpectralC_apply]; simp
    · simp
    · intro t; rw [hyperbolicWhq_eq_star_hyperbolicWhp]; simp
    · intro t; rw [hyperbolicWhq_eq_star_hyperbolicWhp]; simp
  rw [isDiagonalReduction_def] at hdiag
  ext t z j
  rw [hyperbolicSol4Q_apply, hp_eq]
  fin_cases j
  · simpa using (hdiag t z).1.symm
  · simpa using (hdiag t z).2.symm

/-- The hyperbolic dark-soliton pair `(hyperbolicSol4P, hyperbolicSol4Q)` satisfies the vector
Kundu–Eckhaus PDE `IsKunduEckhausSolution (α : ℂ)` for all real parameters `a, c₁, k₁, k₂, α`. -/
theorem isKunduEckhausSolution_hyperbolicSol4 (a c₁ k₁ k₂ α : ℝ) :
    IsKunduEckhausSolution (α : ℂ)
      (hyperbolicSol4P a c₁ k₁ k₂ α) (hyperbolicSol4Q a c₁ k₁ k₂ α) := by
  obtain ⟨hp, hq⟩ := hyperbolicSol4_eq_travelingWave a c₁ k₁ k₂ α
  rw [hp, hq]
  exact isKunduEckhausSolution_travelingWave c₁
    (hyperbolicSpectralC a c₁ k₁) (hyperbolicSpectralC a c₁ k₂) (α : ℂ)
    (hyperbolicWhp a k₁) (hyperbolicWhp a k₂)
    (hyperbolicWhq a k₁) (hyperbolicWhq a k₂)
    (isReducedLinearODE_hyperbolicWhp a c₁ k₁ k₂)

/-- The hyperbolic dark-soliton pair `(hyperbolicSol4P, hyperbolicSol4Q)` satisfies the focusing
involution `IsDiagonalReduction 1 1` (`q_j = p_j^*`). -/
theorem isDiagonalReduction_hyperbolicSol4 (a c₁ k₁ k₂ α : ℝ) :
    IsDiagonalReduction 1 1
      (hyperbolicSol4P a c₁ k₁ k₂ α) (hyperbolicSol4Q a c₁ k₁ k₂ α) := by
  rw [isDiagonalReduction_def]
  intro t z
  simp

/-- At `α = 0`, `(hyperbolicSol4P, hyperbolicSol4Q)` solves the vector Manakov system
`IsManakovSolution`. -/
theorem isManakovSolution_hyperbolicSol4 (a c₁ k₁ k₂ : ℝ) :
    IsManakovSolution
      (hyperbolicSol4P a c₁ k₁ k₂ 0) (hyperbolicSol4Q a c₁ k₁ k₂ 0) := by
  rw [isManakovSolution_def]
  simpa using isKunduEckhausSolution_hyperbolicSol4 a c₁ k₁ k₂ 0

/-! ### Coincidence at `a = 1` and counterexample at `a = 2, α = 1` -/

/-- Phase expression formed with the `1 / a`-scaled integrand
`a tanh²(a τ) + (k₁² + k₂²) / (2 a)`. -/
noncomputable def hyperbolicPrintedPhase (a c₁ k₁ k₂ α k_j t z₁ : ℝ) : ℝ :=
  (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁),
      (a * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / (2 * a))

theorem hyperbolicPrintedPhase_def (a c₁ k₁ k₂ α k_j : ℝ) :
    hyperbolicPrintedPhase a c₁ k₁ k₂ α k_j = fun t z₁ ↦
      (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁),
          (a * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / (2 * a)) := by rfl

@[simp, grind =]
theorem hyperbolicPrintedPhase_apply (a c₁ k₁ k₂ α k_j t z₁ : ℝ) :
    hyperbolicPrintedPhase a c₁ k₁ k₂ α k_j t z₁ =
      (c₁ / 2 + k_j) * t + hyperbolicWaveNumberM a c₁ k₁ k₂ α k_j * z₁ +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁),
          (a * Real.tanh (a * τ) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) / (2 * a)) := by rfl

/-- First two-component potential formed using the `1 / a`-scaled phase `hyperbolicPrintedPhase`. -/
noncomputable def hyperbolicPrintedP (a c₁ k₁ k₂ α : ℝ) (t z₁ : ℝ) : Fin 2 → ℂ :=
  let T := t - c₁ * z₁
  ![(1 / (Real.sqrt 2 : ℂ)) * ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
      Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₁ t z₁ : ℂ)),
    (1 / (Real.sqrt 2 : ℂ)) * ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
      Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₂ t z₁ : ℂ))]

/-- Conjugate two-component potential formed using `hyperbolicPrintedPhase`. -/
noncomputable def hyperbolicPrintedQ (a c₁ k₁ k₂ α : ℝ) (t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ star (hyperbolicPrintedP a c₁ k₁ k₂ α t z₁ j)

theorem hyperbolicPrintedP_def (a c₁ k₁ k₂ α t z₁ : ℝ) :
    hyperbolicPrintedP a c₁ k₁ k₂ α t z₁ =
      let T := t - c₁ * z₁
      ![(1 / (Real.sqrt 2 : ℂ)) * ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₁ t z₁ : ℂ)),
        (1 / (Real.sqrt 2 : ℂ)) * ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * T) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₂ t z₁ : ℂ))] := by rfl

@[simp, grind =]
theorem hyperbolicPrintedP_apply (a c₁ k₁ k₂ α t z₁ : ℝ) (j : Fin 2) :
    hyperbolicPrintedP a c₁ k₁ k₂ α t z₁ j =
      if j = 0 then
        (1 / (Real.sqrt 2 : ℂ)) *
          ((k₁ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z₁)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₁ t z₁ : ℂ))
      else
        (1 / (Real.sqrt 2 : ℂ)) *
          ((k₂ : ℂ) + Complex.I * (a : ℂ) * (Real.tanh (a * (t - c₁ * z₁)) : ℂ)) *
          Complex.exp (Complex.I * (hyperbolicPrintedPhase a c₁ k₁ k₂ α k₂ t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem hyperbolicPrintedQ_def (a c₁ k₁ k₂ α t z₁ : ℝ) :
    hyperbolicPrintedQ a c₁ k₁ k₂ α t z₁ =
      fun j ↦ star (hyperbolicPrintedP a c₁ k₁ k₂ α t z₁ j) := by rfl

@[simp, grind =]
theorem hyperbolicPrintedQ_apply (a c₁ k₁ k₂ α t z₁ : ℝ) (j : Fin 2) :
    hyperbolicPrintedQ a c₁ k₁ k₂ α t z₁ j = star (hyperbolicPrintedP a c₁ k₁ k₂ α t z₁ j) := by
  rfl

/-- When `a = 1`, `hyperbolicPrintedPhase`, `hyperbolicPrintedP`, and `hyperbolicPrintedQ` coincide
identically with `hyperbolicSol4Phase`, `hyperbolicSol4P`, and `hyperbolicSol4Q`. -/
theorem hyperbolicPrinted_eq_hyperbolicSol4_of_one (c₁ k₁ k₂ α : ℝ) :
    (∀ k_j, hyperbolicPrintedPhase 1 c₁ k₁ k₂ α k_j = hyperbolicSol4Phase 1 c₁ k₁ k₂ α k_j) ∧
    hyperbolicPrintedP 1 c₁ k₁ k₂ α = hyperbolicSol4P 1 c₁ k₁ k₂ α ∧
    hyperbolicPrintedQ 1 c₁ k₁ k₂ α = hyperbolicSol4Q 1 c₁ k₁ k₂ α := by
  have hph : ∀ k_j,
      hyperbolicPrintedPhase 1 c₁ k₁ k₂ α k_j = hyperbolicSol4Phase 1 c₁ k₁ k₂ α k_j := by
    intro k_j
    ext t z₁
    simp [hyperbolicPrintedPhase_apply, hyperbolicSol4Phase_apply]
  have hp : hyperbolicPrintedP 1 c₁ k₁ k₂ α = hyperbolicSol4P 1 c₁ k₁ k₂ α := by
    ext t z₁ j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hyperbolicPrintedP_apply, hyperbolicSol4P_apply,
        ↓reduceIte, hph k₁]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, Fin.isValue, hyperbolicPrintedP_apply, hyperbolicSol4P_apply,
        h10, ↓reduceIte, hph k₂]
  refine ⟨hph, hp, ?_⟩
  ext t z₁ j
  rw [hyperbolicPrintedQ_apply, hyperbolicSol4Q_apply, hp]

/-- Counterexample showing that the `1 / a`-scaled phase integrand does not solve the vector
Kundu–Eckhaus PDE for `a = 2 > 0`, `k₁ = 1`, `k₂ = 0`, `c₁ = 0`, and `α = 1`. -/
theorem hyperbolicSol4_printed_integrand_counterexample :
    ¬ IsKunduEckhausSolution 1
      (hyperbolicPrintedP 2 0 1 0 1) (hyperbolicPrintedQ 2 0 1 0 1) := by
  intro hsol
  rw [isKunduEckhausSolution_def] at hsol
  have hpde := congrFun ((hsol.2.2 0 0).1) 1
  let p := hyperbolicPrintedP 2 0 1 0 1
  let q := hyperbolicPrintedQ 2 0 1 0 1
  let φ : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, (2 * Real.tanh (2 * x) ^ 2 + (1 : ℝ) / 4)
  have hcont_int : Continuous (fun x : ℝ ↦ 2 * Real.tanh (2 * x) ^ 2 + (1 : ℝ) / 4) :=
    ((continuous_const.mul ((Real.continuous_tanh.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const)
  have hφ_zero : φ 0 = 0 := intervalIntegral.integral_same
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (2 * Real.tanh (2 * τ) ^ 2 + (1 : ℝ) / 4) τ :=
    fun τ ↦ integral_hasDerivAt_right_cont_real hcont_int τ
  have hφc_deriv : ∀ τ : ℝ,
      HasDerivAt (fun x : ℝ ↦ (φ x : ℂ))
        ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + (1 : ℂ) / 4) τ := fun τ ↦ by
    have hc : HasDerivAt (fun x : ℝ ↦ (φ x : ℂ))
        ((2 * Real.tanh (2 * τ) ^ 2 + (1 : ℝ) / 4 : ℝ) : ℂ) τ := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hφ_deriv τ)
    convert hc using 1
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one]
  let E1 : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * ((τ : ℂ) + (φ τ : ℂ)))
  let E2 : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (φ τ : ℂ))
  have hE2_zero : E2 0 = 1 := by simp [E2, hφ_zero]
  have hE1_deriv : ∀ τ : ℝ,
      HasDerivAt E1
        (E1 τ * (Complex.I * (1 + ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + 1 / 4)))) τ :=
    fun τ ↦ by
      have ht1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)
      exact hasDerivAt_cexp_comp ((ht1.add (hφc_deriv τ)).const_mul Complex.I)
  have hE2_deriv : ∀ τ : ℝ,
      HasDerivAt E2 (E2 τ * (Complex.I * ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + 1 / 4))) τ :=
    fun τ ↦ hasDerivAt_cexp_comp ((hφc_deriv τ).const_mul Complex.I)
  let A1 : ℝ → ℂ := fun τ ↦
    (1 / (Real.sqrt 2 : ℂ)) * (1 + 2 * Complex.I * (Real.tanh (2 * τ) : ℂ))
  let A2 : ℝ → ℂ := fun τ ↦
    (1 / (Real.sqrt 2 : ℂ)) * (2 * Complex.I * (Real.tanh (2 * τ) : ℂ))
  have hA2_zero : A2 0 = 0 := by simp [A2]
  have hA1_deriv : ∀ τ : ℝ,
      HasDerivAt A1
        ((1 / (Real.sqrt 2 : ℂ)) *
          (4 * Complex.I * (1 - (Real.tanh (2 * τ) : ℂ) ^ 2))) τ := fun τ ↦ by
    have h1 := ((hasDerivAt_ofReal_tanh_mul 2 τ).const_mul (2 * Complex.I)).const_add 1
    convert h1.const_mul (1 / (Real.sqrt 2 : ℂ)) using 1
    simp only [Complex.ofReal_ofNat]
    ring
  have hA2_deriv : ∀ τ : ℝ,
      HasDerivAt A2
        ((1 / (Real.sqrt 2 : ℂ)) *
          (4 * Complex.I * (1 - (Real.tanh (2 * τ) : ℂ) ^ 2))) τ := fun τ ↦ by
    convert ((hasDerivAt_ofReal_tanh_mul 2 τ).const_mul (2 * Complex.I)).const_mul
      (1 / (Real.sqrt 2 : ℂ)) using 1
    simp only [Complex.ofReal_ofNat]
    ring
  have hp_t_eq : (fun τ : ℝ ↦ p τ 0) = fun τ ↦ ![A1 τ * E1 τ, A2 τ * E2 τ] := by
    have hdiv : (1 ^ 2 + 0 ^ 2) / (2 * (2 : ℝ)) = (1 : ℝ) / 4 := by norm_num
    ext τ j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, p, hyperbolicPrintedP_apply, ↓reduceIte,
        hyperbolicPrintedPhase_apply, hyperbolicWaveNumberM_apply, Matrix.cons_val_zero]
      rw [show τ - 0 * 0 = τ by ring, hdiv]
      dsimp only [A1, E1, φ]
      congr 1
      · simp only [Complex.ofReal_one, Complex.ofReal_ofNat]; ring
      · congr 1
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, Fin.isValue, p, hyperbolicPrintedP_apply, h10, ↓reduceIte,
        hyperbolicPrintedPhase_apply, hyperbolicWaveNumberM_apply, Matrix.cons_val_one]
      rw [show τ - 0 * 0 = τ by ring, hdiv]
      dsimp only [A2, E2, φ]
      congr 1
      · simp only [Complex.ofReal_zero, Complex.ofReal_ofNat]; ring
      · congr 1
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
  let d0 : ℝ → ℂ := fun τ ↦
    ((1 / (Real.sqrt 2 : ℂ)) * (4 * Complex.I * (1 - (Real.tanh (2 * τ) : ℂ) ^ 2)) +
      A1 τ * (Complex.I * (1 + ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + 1 / 4)))) * E1 τ
  let d1 : ℝ → ℂ := fun τ ↦
    ((1 / (Real.sqrt 2 : ℂ)) * (4 * Complex.I * (1 - (Real.tanh (2 * τ) : ℂ) ^ 2)) +
      A2 τ * (Complex.I * ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + 1 / 4))) * E2 τ
  have hd0_at : ∀ τ : ℝ, HasDerivAt (fun x ↦ A1 x * E1 x) (d0 τ) τ := fun τ ↦ by
    convert (hA1_deriv τ).mul (hE1_deriv τ) using 1
    dsimp only [d0]; ring
  have hd1_at : ∀ τ : ℝ, HasDerivAt (fun x ↦ A2 x * E2 x) (d1 τ) τ := fun τ ↦ by
    convert (hA2_deriv τ).mul (hE2_deriv τ) using 1
    dsimp only [d1]; ring
  have hdt_vec : ∀ τ : ℝ, dt p τ 0 = ![d0 τ, d1 τ] := fun τ ↦ by
    rw [dt_def, hp_t_eq]
    exact (hasDerivAt_fin2 (hd0_at τ) (hd1_at τ)).deriv
  have hdd0_at0 : DifferentiableAt ℝ d0 0 := by
    have hT : DifferentiableAt ℝ (fun τ : ℝ ↦ (Real.tanh (2 * τ) : ℂ)) 0 :=
      (hasDerivAt_ofReal_tanh_mul 2 0).differentiableAt
    dsimp only [d0]
    exact (((differentiableAt_const _).mul
        ((differentiableAt_const _).mul ((differentiableAt_const _).sub (hT.pow 2)))).add
      ((hA1_deriv 0).differentiableAt.mul
        ((differentiableAt_const _).mul ((differentiableAt_const _).add
          (((differentiableAt_const _).mul (hT.pow 2)).add
            (differentiableAt_const _)))))).mul (hE1_deriv 0).differentiableAt
  have hdd1_at0 : HasDerivAt d1 (-(2 : ℂ) / (Real.sqrt 2 : ℂ)) 0 := by
    have ht0 := hasDerivAt_ofReal_tanh_mul 2 0
    have hsq0 : HasDerivAt (fun τ : ℝ ↦ 1 - (Real.tanh (2 * τ) : ℂ) ^ 2) 0 0 := by
      convert (ht0.pow 2).const_sub 1 using 1
      simp
    have hterm1 : HasDerivAt
        (fun τ : ℝ ↦ (1 / (Real.sqrt 2 : ℂ)) *
          (4 * Complex.I * (1 - (Real.tanh (2 * τ) : ℂ) ^ 2))) 0 0 := by
      convert (hsq0.const_mul (4 * Complex.I)).const_mul (1 / (Real.sqrt 2 : ℂ)) using 1
      ring
    have hpoly0 : HasDerivAt
        (fun τ : ℝ ↦ Complex.I * ((2 : ℂ) * (Real.tanh (2 * τ) : ℂ) ^ 2 + 1 / 4)) 0 0 := by
      convert ((((ht0.pow 2).const_mul 2).add_const (1 / 4)).const_mul Complex.I) using 1
      simp
    have hterm2 := (hA2_deriv 0).mul hpoly0
    have hprod := (hterm1.add hterm2).mul
      (show HasDerivAt (fun τ ↦ E2 τ) _ 0 from hE2_deriv 0)
    dsimp only [d1]
    convert hprod using 1
    simp only [Pi.add_apply, Pi.mul_apply, hA2_zero, hE2_zero, mul_zero, Real.tanh_zero,
      Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_add]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    simp only [hI2]
    ring
  have hdtt_val : dtt p 0 0 1 = -(2 : ℂ) / (Real.sqrt 2 : ℂ) := by
    rw [dtt_def, funext hdt_vec, (hasDerivAt_fin2 hdd0_at0.hasDerivAt hdd1_at0).deriv]
    simp
  have hdt_val : dt p 0 0 1 = (4 * Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [hdt_vec 0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, d1, hA2_zero, hE2_zero, mul_zero,
      Real.tanh_zero, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one]
    ring
  let m1 := hyperbolicWaveNumberM 2 0 1 0 1 1
  have hp_z_eq : (fun ζ : ℝ ↦ p 0 ζ) =
      fun ζ : ℝ ↦ ![(1 / (Real.sqrt 2 : ℂ)) * Complex.exp (Complex.I * (m1 : ℂ) * (ζ : ℂ)), 0] := by
    ext ζ j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, p, hyperbolicPrintedP_apply, ↓reduceIte,
        hyperbolicPrintedPhase_apply, Matrix.cons_val_zero]
      rw [show 2 * (0 - 0 * ζ) = 0 by ring, show 0 - 0 * ζ = 0 by ring,
        Real.tanh_zero, intervalIntegral.integral_same]
      dsimp only [m1]
      congr 1
      · simp only [Complex.ofReal_one, Complex.ofReal_zero]
        ring
      · congr 1
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero]
        ring
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [p, hyperbolicPrintedP_apply, h10]
  have hz0_diff : DifferentiableAt ℝ
      (fun ζ : ℝ ↦ (1 / (Real.sqrt 2 : ℂ)) * Complex.exp (Complex.I * (m1 : ℂ) * (ζ : ℂ))) 0 :=
    (differentiableAt_const _).mul
      (Complex.differentiable_exp.differentiableAt.comp 0
        ((differentiableAt_const _).mul Complex.ofRealCLM.differentiable.differentiableAt))
  have hdz_val : dz p 0 0 1 = 0 := by
    rw [dz_def, hp_z_eq, (hasDerivAt_fin2 hz0_diff.hasDerivAt (hasDerivAt_const 0 0)).deriv]
    simp
  have hp00_1 : p 0 0 1 = 0 := by rw [congrFun hp_z_eq 0]; simp
  have hpq00 : dotProduct (p 0 0) (q 0 0) = 1 / 2 := by
    rw [dotProduct_fin2]
    have hp00_0 : p 0 0 0 = 1 / (Real.sqrt 2 : ℂ) := by
      rw [congrFun hp_z_eq 0]; simp
    have hq00_0 : q 0 0 0 = 1 / (Real.sqrt 2 : ℂ) := by
      rw [show q 0 0 0 = star (p 0 0 0) from rfl, hp00_0]
      simp
    have hq00_1 : q 0 0 1 = 0 := by
      rw [show q 0 0 1 = star (p 0 0 1) from rfl, hp00_1]
      simp
    rw [hp00_0, hq00_0, hp00_1, hq00_1]
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp
    rw [hsqrt2_sq]
    ring
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hpde
  change Complex.I * dz p 0 0 1 =
      -dtt p 0 0 1 + 2 * Complex.I * 1 * dotProduct (p 0 0) (q 0 0) * dt p 0 0 1 +
        (2 * dotProduct (p 0 0) (q 0 0) - 1 ^ 2 * dotProduct (p 0 0) (q 0 0) ^ 2 +
          2 * Complex.I * 1 * dotProduct (p 0 0) (dt q 0 0)) * p 0 0 1 at hpde
  rw [hdz_val, hdtt_val, hpq00, hdt_val, hp00_1] at hpde
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne : (0 : ℂ) = -(2 : ℂ) / (Real.sqrt 2 : ℂ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hpde + (4 / (Real.sqrt 2 : ℂ)) * hI2
  have h20 : (-2 : ℂ) = 0 := by
    field_simp at hne
    linear_combination -hne
  norm_num at h20

end Papers.arxiv_2211_12895
