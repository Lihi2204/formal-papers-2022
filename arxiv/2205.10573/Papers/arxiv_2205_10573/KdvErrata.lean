module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v1), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10573.KdvSolitons

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Benchmark-Domain Counterexamples for the Two-Soliton KdV Formula

Concrete benchmark-domain counterexamples for Section 5.1.5 (`\label{two_solitons}`, Eq. (9)) of
Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v1`):

1. **Flux-parameter discrepancy (`p = 6` vs `p = 3`)**: `kdvFluxResidual_six_kdvTwoSoliton_pos`
   and `kdvFluxResidual_six_kdvTwoSoliton_ne_zero` show that the two-soliton profile
   `kdvTwoSoliton` satisfies the flux-form KdV equation $\partial_t u + p \partial_x(u^2) +
   \partial_x^3 u = 0$ at $p = 3$, whereas at $p = 6$ (quoted on line 275 alongside the flux-form
   PDE of line 266) the residual is strictly positive at $(x, t) = (3/5, 0)$ for
   $(a_1, a_2, x_0^1, x_0^2) = (16, 10, -3/5, -1/2)$.
2. **Literal unsquared Eq. (9) profile**: `kdvTwoSolitonLiteral` models Eq. (9) verbatim with
   unsquared $\sinh \phi_1$ and $\cosh \phi_2$ in the numerator, and
   `kdvFluxResidual_three_kdvTwoSolitonLiteral_ne_zero` /
   `kdvFluxResidual_six_kdvTwoSolitonLiteral_ne_zero` prove that it fails the flux-form KdV
   equation on the paper's benchmark domain for both $p = 3$ and $p = 6$.

## Main declarations

- `Papers.arxiv_2205_10573.kdvTwoSolitonLiteral`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonLiteral_def`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonLiteral_apply`.
- `Papers.arxiv_2205_10573.kdvFluxResidual_six_kdvTwoSoliton_pos`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_six_kdvTwoSoliton_ne_zero`.
- `Papers.arxiv_2205_10573.kdvFluxResidual_three_kdvTwoSolitonLiteral_ne_zero`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_six_kdvTwoSolitonLiteral_ne_zero`.

## Source correspondence

Cites `main.tex` (`arXiv:2205.10573v1`):
- `\label{section:operators.subsection:kdv_equation}` and `\label{two_solitons}` (Eq. (9),
  lines 266 and 275–285): all declarations in this module.

## Formalization Notes

Documents the two-soliton benchmark discrepancies recorded in `README.md#formalization-notes`:
1. Line 266 writes the flux-form KdV equation
   $\partial_t u + p \partial_x(u^2) + \partial_x^3 u = 0$, while line 275 sets $p = 6$ (the
   convective coefficient of $u \partial_x u$) instead of $p = 3$.
2. Lines 280–282 (Eq. (9)) write
   $\psi_1 = 2 a_2^2 (a_1^2 - a_2^2) \sinh \phi_1$ and
   $\psi_2 = 2 a_1^2 (a_1^2 - a_2^2) \cosh \phi_2$ with unsquared hyperbolic functions instead
   of $\sinh^2 \phi_1$ and $\cosh^2 \phi_2$.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2205_10573

/-- Literal unsquared formula from Eq. (9) (`\label{two_solitons}`, lines 280–282 of
`arXiv:2205.10573v1`), with unsquared $\sinh \phi_1$ and $\cosh \phi_2$ in the numerator. -/
def kdvTwoSolitonLiteral (a₁ a₂ x₀₁ x₀₂ x t : ℝ) : ℝ :=
  (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) +
      2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t)) /
    (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2

/-- Definitional formula for `kdvTwoSolitonLiteral`. -/
lemma kdvTwoSolitonLiteral_def (a₁ a₂ x₀₁ x₀₂ : ℝ) :
    kdvTwoSolitonLiteral a₁ a₂ x₀₁ x₀₂ = fun x t ↦
      (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) +
          2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t)) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2 := by rfl

/-- Pointwise evaluation of `kdvTwoSolitonLiteral`. -/
@[simp, grind =] lemma kdvTwoSolitonLiteral_apply (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSolitonLiteral a₁ a₂ x₀₁ x₀₂ x t =
      (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) +
          2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t)) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2 := by rfl

/-- On the paper's benchmark parameter domain (`a₁ = 16 ∈ [10, 25]`, `χ = 5 / 8 ∈ [1 / 2, 1]`,
`a₂ = 10 = χ * a₁`, `x₀₁ = -3 / 5`, `x₀₂ = -1 / 2`, `x = 3 / 5 ∈ [-1, 1]`,
`t = 0 ∈ [0, 5 / 1000]`), `kdvFluxResidual 6` of `kdvTwoSoliton` is strictly positive. -/
theorem kdvFluxResidual_six_kdvTwoSoliton_pos :
    (16 : ℝ) ∈ Set.Icc 10 25 ∧ (5 / 8 : ℝ) ∈ Set.Icc (1 / 2) 1 ∧
      (10 : ℝ) = (5 / 8 : ℝ) * 16 ∧ (3 / 5 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (0 : ℝ) ∈ Set.Icc 0 (5 / 1000) ∧
      0 < kdvFluxResidual 6 (kdvTwoSoliton 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have ha₁ : (0 : ℝ) < 16 := by norm_num
  have ha₂ : |(10 : ℝ)| ≤ 16 := by norm_num
  have hφ₁ : kdvTwoSolitonPhase 16 (-3 / 5) (3 / 5) 0 = 0 := by
    rw [kdvTwoSolitonPhase_apply]; norm_num
  have hφ₂ : kdvTwoSolitonPhase 10 (-1 / 2) (3 / 5) 0 = 1 := by
    rw [kdvTwoSolitonPhase_apply]; norm_num
  have hf_pos := kdvTwoSolitonTau_pos ha₁ ha₂ (-3 / 5) (-1 / 2) (3 / 5) 0
  have hs₁2 : HasDerivAt (fun y ↦ Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) ^ 2) 0
      (3 / 5) :=
    ((hasDerivAt_sinh_phase_x 16 (-3 / 5) (3 / 5) 0).fun_pow 2).congr_deriv
      (by rw [hφ₁, Real.sinh_zero]; simp)
  have hc₂2 : HasDerivAt (fun y ↦ Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) y 0) ^ 2)
      (20 * Real.cosh 1 * Real.sinh 1) (3 / 5) :=
    ((hasDerivAt_cosh_phase_x 10 (-1 / 2) (3 / 5) 0).fun_pow 2).congr_deriv
      (by rw [hφ₂]; simp only [Nat.cast_ofNat]; ring)
  have hnum_d : HasDerivAt (fun y ↦
      2 * (10 : ℝ) ^ 2 * (16 ^ 2 - 10 ^ 2) * Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) ^ 2 +
        2 * 16 ^ 2 * (16 ^ 2 - 10 ^ 2) * Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) y 0) ^ 2)
      (4 * 16 ^ 2 * 10 * (16 ^ 2 - 10 ^ 2) * Real.cosh 1 * Real.sinh 1) (3 / 5) :=
    ((hs₁2.const_mul _).fun_add (hc₂2.const_mul _)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun y ↦ kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) y 0 ^ 2) 0 (3 / 5) :=
    ((hasDerivAt_kdvTwoSolitonTau_x 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0).fun_pow 2).congr_deriv
      (by rw [hφ₁, Real.sinh_zero]; simp)
  have hu_d : HasDerivAt (fun y ↦ kdvTwoSoliton 16 10 (-3 / 5) (-1 / 2) y 0)
      (4 * 16 ^ 2 * 10 * (16 ^ 2 - 10 ^ 2) * Real.cosh 1 * Real.sinh 1 /
        (kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0) ^ 2) (3 / 5) := by
    simp only [kdvTwoSoliton_apply]
    exact (hnum_d.fun_div hden_d (pow_ne_zero 2 hf_pos.ne')).congr_deriv
      (by field_simp [hf_pos.ne']; ring)
  have hsub := kdvFluxResidual_sub_kdvFluxResidual hu_d.differentiableAt 6 3
  rw [kdvFluxResidual_three_kdvTwoSoliton ha₁ ha₂ (-3 / 5) (-1 / 2) (3 / 5) 0, sub_zero,
    hu_d.deriv] at hsub
  have hsinh1 : 0 < Real.sinh 1 := by
    have htanh1 : 0 < Real.tanh 1 := by rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]; norm_num
    rw [Real.tanh_eq_sinh_div_cosh] at htanh1
    exact (div_pos_iff_of_pos_right (Real.cosh_pos 1)).mp htanh1
  have hc1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hu_pos : 0 < kdvTwoSoliton 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0 := by
    rw [kdvTwoSoliton_apply, hφ₁, hφ₂, Real.sinh_zero]; positivity
  have hud_pos : 0 < 4 * 16 ^ 2 * 10 * (16 ^ 2 - 10 ^ 2) * Real.cosh 1 * Real.sinh 1 /
      (kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0) ^ 2 := by positivity
  rw [hsub]; nlinarith

/-- Non-vanishing of `kdvFluxResidual 6` on `kdvTwoSoliton 16 10 (-3 / 5) (-1 / 2)` at
`(x, t) = (3 / 5, 0)`. -/
theorem kdvFluxResidual_six_kdvTwoSoliton_ne_zero :
    kdvFluxResidual 6 (kdvTwoSoliton 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 ≠ 0 :=
  kdvFluxResidual_six_kdvTwoSoliton_pos.2.2.2.2.2.ne'

private lemma deriv_and_thirdDeriv_div_sq {N f : ℝ → ℝ} {x : ℝ}
    (hN : ContDiff ℝ 3 N) (hf : ContDiff ℝ 3 f) (hfn : ∀ y, f y ≠ 0) (hfx : deriv f x = 0) :
    deriv (fun y ↦ N y / (f y) ^ 2) x = deriv N x / (f x) ^ 2 ∧
      iteratedDeriv 3 (fun y ↦ N y / (f y) ^ 2) x =
        (iteratedDeriv 3 N x * (f x) ^ 2 - 6 * deriv N x * f x * iteratedDeriv 2 f x -
          2 * N x * f x * iteratedDeriv 3 f x) / (f x) ^ 4 := by
  have hd0 {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) (y : ℝ) :=
    ((hh.differentiable (by norm_num)).differentiableAt (x := y)).hasDerivAt
  have hd1 {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) (y : ℝ) :
      HasDerivAt (deriv h) (iteratedDeriv 2 h y) y := by
    have d := ((hh.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt
      (x := y)).hasDerivAt
    rwa [← congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one] at d
  have hd2 {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) :
      HasDerivAt (iteratedDeriv 2 h) (iteratedDeriv 3 h x) x := by
    rw [congr_fun (iteratedDeriv_succ (n := 2)) x]
    exact ((hh.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt).hasDerivAt
  have hdg (y : ℝ) : HasDerivAt (fun z ↦ N z / (f z) ^ 2)
      ((deriv N y * f y - 2 * N y * deriv f y) / (f y) ^ 3) y :=
    ((hd0 hN y).fun_div ((hd0 hf y).fun_pow 2) (pow_ne_zero 2 (hfn y))).congr_deriv
      (by simp only [Nat.cast_ofNat]; field_simp [hfn y]; ring)
  have hdg1 (y : ℝ) : HasDerivAt (deriv (fun z ↦ N z / (f z) ^ 2))
      ((iteratedDeriv 2 N y * (f y) ^ 2 - 4 * deriv N y * f y * deriv f y -
          2 * N y * f y * iteratedDeriv 2 f y + 6 * N y * (deriv f y) ^ 2) / (f y) ^ 4) y := by
    rw [funext fun z ↦ (hdg z).deriv]
    exact ((((hd1 hN y).fun_mul (hd0 hf y)).fun_sub
      (((hd0 hN y).const_mul 2).fun_mul (hd1 hf y))).fun_div
      ((hd0 hf y).fun_pow 3) (pow_ne_zero 3 (hfn y))).congr_deriv
      (by simp only [Nat.cast_ofNat]; field_simp [hfn y]; ring)
  refine ⟨by rw [(hdg x).deriv, hfx]; field_simp [hfn x]; ring, ?_⟩
  rw [congr_fun (iteratedDeriv_succ (n := 2)) x, show iteratedDeriv 2 (fun z ↦ N z / (f z) ^ 2) =
    fun y ↦ (iteratedDeriv 2 N y * (f y) ^ 2 - 4 * deriv N y * f y * deriv f y -
      2 * N y * f y * iteratedDeriv 2 f y + 6 * N y * (deriv f y) ^ 2) / (f y) ^ 4 from
    funext fun y ↦ by rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one,
      (hdg1 y).deriv]]
  have hf2 : HasDerivAt (fun z ↦ (f z) ^ 2) 0 x :=
    ((hd0 hf x).fun_pow 2).congr_deriv (by rw [hfx]; simp)
  have hf4 : HasDerivAt (fun z ↦ (f z) ^ 4) 0 x :=
    ((hd0 hf x).fun_pow 4).congr_deriv (by rw [hfx]; simp)
  have hdf_sq : HasDerivAt (fun z ↦ (deriv f z) ^ 2) 0 x :=
    ((hd1 hf x).fun_pow 2).congr_deriv (by rw [hfx]; simp)
  have hd_all := ((((((hd2 hN).fun_mul hf2).fun_sub
      ((((hd1 hN x).const_mul 4).fun_mul (hd0 hf x)).fun_mul (hd1 hf x))).fun_sub
      ((((hd0 hN x).const_mul 2).fun_mul (hd0 hf x)).fun_mul (hd2 hf))).fun_add
      (((hd0 hN x).const_mul 6).fun_mul hdf_sq)).fun_div hf4 (pow_ne_zero 4 (hfn x)))
  rw [hd_all.deriv, hfx]; field_simp [hfn x]; ring

private lemma kdvFluxResidual_kdvTwoSolitonLiteral_eval (p : ℝ) :
    kdvFluxResidual p (kdvTwoSolitonLiteral 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 =
      ((-3322800 - 9696960 * Real.sinh 1) * Real.cosh 1 +
          p * (1216800 + 1946880 * Real.sinh 1)) / (Real.cosh 1) ^ 3 := by
  let g := kdvTwoSolitonLiteral 16 10 (-3 / 5) (-1 / 2)
  let f : ℝ → ℝ := fun y ↦ kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) y 0
  let N : ℝ → ℝ := fun y ↦
    2 * (10 : ℝ) ^ 2 * (16 ^ 2 - 10 ^ 2) * Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) +
      2 * 16 ^ 2 * (16 ^ 2 - 10 ^ 2) * Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) y 0)
  have hfn : ∀ y, f y ≠ 0 := fun y ↦
    (kdvTwoSolitonTau_pos (by norm_num : (0 : ℝ) < 16) (by norm_num) (-3 / 5) (-1 / 2) y 0).ne'
  have hφ₁ : kdvTwoSolitonPhase 16 (-3 / 5) (3 / 5) 0 = 0 := by
    rw [kdvTwoSolitonPhase_apply]; norm_num
  have hφ₂ : kdvTwoSolitonPhase 10 (-1 / 2) (3 / 5) 0 = 1 := by
    rw [kdvTwoSolitonPhase_apply]; norm_num
  have hf_sm : ContDiff ℝ 3 f :=
    (show ContDiff ℝ ⊤ (Function.uncurry (kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2)) ∘
      fun y ↦ (y, (0 : ℝ))) from (contDiff_kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2)).comp
        (contDiff_id.prodMk contDiff_const)).of_le le_top
  have hN_sm : ContDiff ℝ 3 N := by
    have hp (a x₀ : ℝ) : ContDiff ℝ 3 (fun y ↦ kdvTwoSolitonPhase a x₀ y 0) := by
      simp only [kdvTwoSolitonPhase_apply]; fun_prop
    exact (contDiff_const.mul ((Real.contDiff_sinh.of_le le_top).comp (hp 16 (-3 / 5)))).add
      (contDiff_const.mul ((Real.contDiff_cosh.of_le le_top).comp (hp 10 (-1 / 2))))
  have hf0 : f (3 / 5) = 16 * Real.cosh 1 := by
    dsimp [f]; rw [kdvTwoSolitonTau_apply, hφ₁, hφ₂, Real.cosh_zero, Real.sinh_zero]; ring
  have hfx0 : deriv f (3 / 5) = 0 := by
    dsimp [f]; rw [deriv_kdvTwoSolitonTau_x, hφ₁, Real.sinh_zero]; ring
  have hfxx0 : iteratedDeriv 2 f (3 / 5) = 2496 * Real.cosh 1 := by
    dsimp [f]; rw [iteratedDeriv_two_kdvTwoSolitonTau_x, hφ₁, hφ₂, Real.cosh_zero, Real.sinh_zero]
    ring
  have hfxxx0 : iteratedDeriv 3 f (3 / 5) = 49920 * Real.sinh 1 := by
    dsimp [f]; rw [iteratedDeriv_three_kdvTwoSolitonTau_x, hφ₁, hφ₂, Real.cosh_zero, Real.sinh_zero]
    ring
  have hN0 : N (3 / 5) = 79872 * Real.cosh 1 := by dsimp [N]; rw [hφ₁, hφ₂, Real.sinh_zero]; ring
  have hdN (y : ℝ) : HasDerivAt N
      (499200 * Real.cosh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) +
        798720 * Real.sinh (kdvTwoSolitonPhase 10 (-1 / 2) y 0)) y :=
    (((hasDerivAt_sinh_phase_x 16 (-3 / 5) y 0).const_mul (2 * 10 ^ 2 * (16 ^ 2 - 10 ^ 2))).fun_add
      ((hasDerivAt_cosh_phase_x 10 (-1 / 2) y 0).const_mul
        (2 * 16 ^ 2 * (16 ^ 2 - 10 ^ 2)))).congr_deriv (by ring)
  have hdN1 (y : ℝ) : HasDerivAt (deriv N)
      (7987200 * Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) +
        7987200 * Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) y 0)) y := by
    rw [funext fun z ↦ (hdN z).deriv]
    exact (((hasDerivAt_cosh_phase_x 16 (-3 / 5) y 0).const_mul 499200).fun_add
      ((hasDerivAt_sinh_phase_x 10 (-1 / 2) y 0).const_mul 798720)).congr_deriv (by ring)
  have hN3_0 : iteratedDeriv 3 N (3 / 5) = 127795200 + 79872000 * Real.sinh 1 := by
    rw [congr_fun (iteratedDeriv_succ (n := 2)) (3 / 5), show iteratedDeriv 2 N = fun y ↦
      7987200 * Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) y 0) +
        7987200 * Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) y 0) from funext fun y ↦ by
      rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one, (hdN1 y).deriv]]
    exact ((((hasDerivAt_sinh_phase_x 16 (-3 / 5) (3 / 5) 0).const_mul 7987200).fun_add
      ((hasDerivAt_cosh_phase_x 10 (-1 / 2) (3 / 5) 0).const_mul 7987200)).congr_deriv
      (by rw [hφ₁, hφ₂, Real.cosh_zero]; ring)).deriv
  obtain ⟨hgx, hgxxx⟩ := deriv_and_thirdDeriv_div_sq hN_sm hf_sm hfn hfx0
  have hc_ne : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hgt : deriv (fun s ↦ g (3 / 5) s) 0 =
      (-1996800 - 5141760 * Real.sinh 1) / (Real.cosh 1) ^ 2 := by
    have hft0 : HasDerivAt (fun s ↦ kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) (3 / 5) s)
        (99840 * Real.sinh 1) 0 :=
      (hasDerivAt_kdvTwoSolitonTau_t 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0).congr_deriv
        (by rw [hφ₁, hφ₂, Real.cosh_zero, Real.sinh_zero]; ring)
    have hden_t : HasDerivAt (fun s ↦ kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) (3 / 5) s ^ 2)
        (2 * (16 * Real.cosh 1) * (99840 * Real.sinh 1)) 0 :=
      (hft0.fun_pow 2).congr_deriv
        (by rw [show kdvTwoSolitonTau 16 10 (-3 / 5) (-1 / 2) (3 / 5) 0 = 16 * Real.cosh 1 from hf0]
            simp only [Nat.cast_ofNat]; ring)
    have hNt0 : HasDerivAt (fun s ↦
        2 * (10 : ℝ) ^ 2 * (16 ^ 2 - 10 ^ 2) *
            Real.sinh (kdvTwoSolitonPhase 16 (-3 / 5) (3 / 5) s) +
          2 * 16 ^ 2 * (16 ^ 2 - 10 ^ 2) *
            Real.cosh (kdvTwoSolitonPhase 10 (-1 / 2) (3 / 5) s))
        (-511180800 - 319488000 * Real.sinh 1) 0 :=
      (((hasDerivAt_sinh_phase_t 16 (-3 / 5) (3 / 5) 0).const_mul _).fun_add
        ((hasDerivAt_cosh_phase_t 10 (-1 / 2) (3 / 5) 0).const_mul _)).congr_deriv
        (by rw [hφ₁, hφ₂, Real.cosh_zero]; ring)
    have hd_gt : HasDerivAt (fun s ↦ g (3 / 5) s) _ 0 :=
      hNt0.fun_div hden_t (pow_ne_zero 2 (hfn (3 / 5)))
    rw [hd_gt.deriv]
    change ((-511180800 - 319488000 * Real.sinh 1) * (f (3 / 5)) ^ 2 -
        N (3 / 5) * (2 * (16 * Real.cosh 1) * (99840 * Real.sinh 1))) / ((f (3 / 5)) ^ 2) ^ 2 = _
    rw [hf0, hN0]; field_simp [hc_ne]; ring
  have hg_diff := ((hN_sm.div (hf_sm.pow 2) fun y ↦ pow_ne_zero 2 (hfn y)).differentiable
    (by norm_num)).differentiableAt (x := 3 / 5)
  rw [kdvFluxResidual_eq_convective hg_diff p, hgt]
  change _ + 2 * p * (N (3 / 5) / (f (3 / 5)) ^ 2) * deriv (fun y ↦ N y / (f y) ^ 2) (3 / 5) +
    iteratedDeriv 3 (fun y ↦ N y / (f y) ^ 2) (3 / 5) = _
  rw [hgx, hgxxx, hN0, (hdN (3 / 5)).deriv, hφ₁, hφ₂, Real.cosh_zero, hN3_0, hf0, hfxx0, hfxxx0]
  field_simp [hc_ne]; ring

private lemma kdvFluxResidual_kdvTwoSolitonLiteral_lt_zero_of_le_six {p : ℝ} (hp : 0 ≤ p)
    (hp6 : p ≤ 6) :
    kdvFluxResidual p (kdvTwoSolitonLiteral 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 < 0 := by
  have he_lo : (33 / 32 : ℝ) ^ 32 ≤ Real.exp 1 := by
    rw [show (1 : ℝ) = (32 : ℕ) * (1 / 32 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 32 : ℝ)]) 32
  have he_inv_lo : (31 / 32 : ℝ) ^ 32 ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg, show (-1 : ℝ) = (32 : ℕ) * (-1 / 32 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 32 : ℝ)]) 32
  have he_hi : Real.exp 1 ≤ (32 / 31 : ℝ) ^ 32 := by
    have hmul : (31 / 32 : ℝ) ^ 32 * Real.exp 1 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right he_inv_lo (Real.exp_pos 1).le
      rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h
    have h := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (32 / 31) ^ 32)
    rwa [← mul_assoc, show (32 / 31 : ℝ) ^ 32 * (31 / 32 : ℝ) ^ 32 = 1 by norm_num, one_mul,
      mul_one] at h
  have he_inv_hi : (Real.exp 1)⁻¹ ≤ (32 / 33 : ℝ) ^ 32 :=
    (inv_anti₀ (by positivity) he_lo).trans_eq (by norm_num)
  have hc_lo : (151 / 100 : ℝ) ≤ Real.cosh 1 := by
    rw [Real.cosh_eq, Real.exp_neg]
    linarith [show (302 / 100 : ℝ) ≤ (33 / 32) ^ 32 + (31 / 32) ^ 32 by norm_num]
  have hs_lo : (23 / 20 : ℝ) ≤ Real.sinh 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    linarith [show (23 / 10 : ℝ) ≤ (33 / 32) ^ 32 - (32 / 33) ^ 32 by norm_num]
  have hs_hi : Real.sinh 1 ≤ 6 / 5 := by
    rw [Real.sinh_eq, Real.exp_neg]
    linarith [show (32 / 31 : ℝ) ^ 32 - (31 / 32) ^ 32 ≤ 12 / 5 by norm_num]
  rw [kdvFluxResidual_kdvTwoSolitonLiteral_eval p]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- On the paper's benchmark parameter domain, `kdvTwoSolitonLiteral` fails the `p = 3` flux-form
KdV equation (`kdvFluxResidual 3 ≠ 0`). -/
theorem kdvFluxResidual_three_kdvTwoSolitonLiteral_ne_zero :
    (16 : ℝ) ∈ Set.Icc 10 25 ∧ (5 / 8 : ℝ) ∈ Set.Icc (1 / 2) 1 ∧
      (10 : ℝ) = (5 / 8 : ℝ) * 16 ∧ (3 / 5 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (0 : ℝ) ∈ Set.Icc 0 (5 / 1000) ∧
      kdvFluxResidual 3 (kdvTwoSolitonLiteral 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (kdvFluxResidual_kdvTwoSolitonLiteral_lt_zero_of_le_six (by norm_num) (by norm_num)).ne⟩

/-- On the paper's benchmark parameter domain, `kdvTwoSolitonLiteral` also fails the `p = 6`
flux-form KdV equation (`kdvFluxResidual 6 ≠ 0`). -/
theorem kdvFluxResidual_six_kdvTwoSolitonLiteral_ne_zero :
    (16 : ℝ) ∈ Set.Icc 10 25 ∧ (5 / 8 : ℝ) ∈ Set.Icc (1 / 2) 1 ∧
      (10 : ℝ) = (5 / 8 : ℝ) * 16 ∧ (3 / 5 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (0 : ℝ) ∈ Set.Icc 0 (5 / 1000) ∧
      kdvFluxResidual 6 (kdvTwoSolitonLiteral 16 10 (-3 / 5) (-1 / 2)) (3 / 5) 0 ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (kdvFluxResidual_kdvTwoSolitonLiteral_lt_zero_of_le_six (by norm_num) (by norm_num)).ne⟩

end Papers.arxiv_2205_10573

end
