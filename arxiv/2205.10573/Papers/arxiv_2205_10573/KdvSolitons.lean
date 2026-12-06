module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# KdV Solitons for Spectral Neural Operator Benchmarks

Exact single-soliton and two-soliton Korteweg–de Vries (KdV) benchmark solutions in Section 5.1.5
of Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **KdV flux-form residual and convective equivalence**: `kdvFluxResidual` models
   $\partial_t u + p \partial_x (u^2) + \partial_x^3 u$ and bridges it to
   `TauCeti.IsKdVSolution 1 α` via `p = α / 2`.
2. **Single KdV soliton (Fornberg–Whitham)**: `kdvSingleSoliton`, exact bridge to
   `TauCeti.kdvSoliton`, smoothness, peak attainment, global solution theorems (`α = 1`,
   `p = 1 / 2`), and non-vanishing of `kdvFluxResidual 1` on the paper's benchmark domain.
3. **Two-soliton KdV interaction (Yoneyama)**: `kdvTwoSolitonPhase`, `kdvTwoSolitonTau`, global
   strict positivity for `0 < a₁` and `|a₂| ≤ a₁`, the repaired squared-numerator profile
   `kdvTwoSoliton`, phase and tau derivative identities, Hirota's bilinear identity, and global KdV
   solution theorems (`α = 6`, `p = 3`).

## Main declarations

- `Papers.arxiv_2205_10573.kdvFluxResidual`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_eq_convective`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_sub_kdvFluxResidual`,
  `Papers.arxiv_2205_10573.isKdVSolution_one_iff_kdvFluxResidual`.
- `Papers.arxiv_2205_10573.kdvSingleSoliton`,
  `Papers.arxiv_2205_10573.kdvSingleSoliton_eq_kdvSoliton`,
  `Papers.arxiv_2205_10573.contDiff_kdvSingleSoliton`,
  `Papers.arxiv_2205_10573.kdvSingleSoliton_neg_self_zero`,
  `Papers.arxiv_2205_10573.kdvSingleSoliton_nonneg`,
  `Papers.arxiv_2205_10573.kdvSingleSoliton_le`,
  `Papers.arxiv_2205_10573.isKdVSolution_kdvSingleSoliton`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_half_kdvSingleSoliton`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_one_kdvSingleSoliton`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_one_kdvSingleSoliton_lt_zero`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_one_kdvSingleSoliton_ne_zero`.
- `Papers.arxiv_2205_10573.kdvTwoSolitonPhase`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonTau`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonTau_eq_add_cosh`,
  `Papers.arxiv_2205_10573.le_kdvTwoSolitonTau`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonTau_pos`,
  `Papers.arxiv_2205_10573.kdvTwoSolitonTau_pos_of_mem_Icc`,
  `Papers.arxiv_2205_10573.kdvTwoSoliton`,
  `Papers.arxiv_2205_10573.contDiff_kdvTwoSolitonTau`,
  `Papers.arxiv_2205_10573.contDiff_kdvTwoSoliton`.
- `Papers.arxiv_2205_10573.hasDerivAt_cosh_phase_x`,
  `Papers.arxiv_2205_10573.hasDerivAt_sinh_phase_x`,
  `Papers.arxiv_2205_10573.hasDerivAt_cosh_phase_t`,
  `Papers.arxiv_2205_10573.hasDerivAt_sinh_phase_t`,
  `Papers.arxiv_2205_10573.hasDerivAt_kdvTwoSolitonTau_x`,
  `Papers.arxiv_2205_10573.deriv_kdvTwoSolitonTau_x`,
  `Papers.arxiv_2205_10573.iteratedDeriv_two_kdvTwoSolitonTau_x`,
  `Papers.arxiv_2205_10573.iteratedDeriv_three_kdvTwoSolitonTau_x`,
  `Papers.arxiv_2205_10573.hasDerivAt_kdvTwoSolitonTau_t`,
  `Papers.arxiv_2205_10573.kdvTwoSoliton_eq_hirota_quotient`,
  `Papers.arxiv_2205_10573.kdvTwoSoliton_eq_deriv_logDeriv`,
  `Papers.arxiv_2205_10573.hirotaPotential_residual_eq`,
  `Papers.arxiv_2205_10573.hirotaBilinear_kdvTwoSolitonTau_eq_zero`,
  `Papers.arxiv_2205_10573.isKdVSolution_kdvTwoSoliton`,
  `Papers.arxiv_2205_10573.kdvFluxResidual_three_kdvTwoSoliton`.

## Source correspondence

Cites `main.tex` (`arXiv:2205.10573v2`):
- Section 5.1.5 (KdV equation, `main.tex` line 268): `kdvFluxResidual`,
  `kdvFluxResidual_eq_convective`, `isKdVSolution_one_iff_kdvFluxResidual`.
- Section 5.1.5, Eq. (9) (`main.tex` line 272): `kdvSingleSoliton`,
  `kdvSingleSoliton_eq_kdvSoliton`, `contDiff_kdvSingleSoliton`,
  `kdvSingleSoliton_neg_self_zero`, `kdvSingleSoliton_le`,
  `isKdVSolution_kdvSingleSoliton`, `kdvFluxResidual_half_kdvSingleSoliton`,
  `kdvFluxResidual_one_kdvSingleSoliton_ne_zero`.
- Section 5.1.5, Eq. (10) (`main.tex` line 278): `kdvTwoSolitonPhase`, `kdvTwoSolitonTau`,
  `kdvTwoSoliton`, `hirotaPotential_residual_eq`, `hirotaBilinear_kdvTwoSolitonTau_eq_zero`,
  `isKdVSolution_kdvTwoSoliton`, `kdvFluxResidual_three_kdvTwoSoliton`.

## Formalization Notes

In `arXiv:2205.10573v2` Section 5.1.5 (lines 268–286), line 268 states the flux-form KdV PDE
$\partial_t u + p \partial_x (u^2) + \partial_x^3 u = 0$, whereas lines 271 and 277 quote the
convective values $p = 1$ (Fornberg–Whitham) and $p = 6$ (Yoneyama) corresponding to flux
parameters $1 / 2$ and $3$; `kdvFluxResidual_one_kdvSingleSoliton_ne_zero` records the non-zero
`p = 1` residual on the single soliton, while the two-soliton benchmark counterexamples and
the unsquared literal Eq. (10) profile live in `KdvErrata.lean`.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2205_10573

namespace TauCeti
export PaperLib.PDE (IsKdVSolution kdvSoliton)
end TauCeti

/-! ### 1. KdV flux-form residual and convective equivalence -/

/-- Pointwise PDE residual of the flux-form Korteweg–de Vries equation
$\partial_t u(x, t) + p \partial_x (u(x, t)^2) + \partial_x^3 u(x, t) = 0$ in `(x, t)` order. -/
@[nolint defsWithUnderscore]
def kdvFluxResidual (p : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + p * deriv (fun y ↦ (u y t) ^ 2) x + iteratedDeriv 3 (fun y ↦ u y t) x

/-- Definitional formula for `kdvFluxResidual`. -/
lemma kdvFluxResidual_def (p : ℝ) (u : ℝ → ℝ → ℝ) :
    kdvFluxResidual p u = fun x t ↦
      deriv (fun s ↦ u x s) t + p * deriv (fun y ↦ (u y t) ^ 2) x +
        iteratedDeriv 3 (fun y ↦ u y t) x := by rfl

/-- Pointwise evaluation of `kdvFluxResidual`. -/
@[simp, grind =] lemma kdvFluxResidual_apply (p : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvFluxResidual p u x t =
      deriv (fun s ↦ u x s) t + p * deriv (fun y ↦ (u y t) ^ 2) x +
        iteratedDeriv 3 (fun y ↦ u y t) x := by rfl

/-- Expansion of `kdvFluxResidual p u x t` into convective form
$\partial_t u + 2 p u \partial_x u + \partial_x^3 u$ when `y ↦ u y t` is differentiable at `x`. -/
theorem kdvFluxResidual_eq_convective {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (p : ℝ) :
    kdvFluxResidual p u x t =
      deriv (fun s ↦ u x s) t + (2 * p) * u x t * deriv (fun y ↦ u y t) x +
        iteratedDeriv 3 (fun y ↦ u y t) x := by
  rw [kdvFluxResidual_apply, deriv_fun_pow hu 2]; ring

/-- Difference of KdV flux residuals at parameters `p` and `q` when `y ↦ u y t` is differentiable
at `x`. -/
theorem kdvFluxResidual_sub_kdvFluxResidual {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (p q : ℝ) :
    kdvFluxResidual p u x t - kdvFluxResidual q u x t =
      2 * (p - q) * u x t * deriv (fun y ↦ u y t) x := by
  rw [kdvFluxResidual_eq_convective hu p, kdvFluxResidual_eq_convective hu q]; ring

/-- Equivalence between `TauCeti.IsKdVSolution 1 α` (written in `(t, x)` argument order) and
vanishing of `kdvFluxResidual (α / 2) u` under temporal differentiability and spatial $C^3$
regularity. -/
theorem isKdVSolution_one_iff_kdvFluxResidual {α : ℝ} {u : ℝ → ℝ → ℝ} :
    TauCeti.IsKdVSolution 1 α (fun t x ↦ u x t) ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (fun x ↦ u x t)) ∧
      (∀ x t : ℝ, kdvFluxResidual (α / 2) u x t = 0) := by
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def]
  simp only [Set.mem_univ, forall_true_left]
  refine and_congr_right fun _ ↦ and_congr_right fun hreg ↦ ⟨fun hpde x t ↦ ?_, fun hflux t x ↦ ?_⟩
  · rw [kdvFluxResidual_eq_convective (((hreg t).differentiable (by norm_num)).differentiableAt) _]
    linarith [hpde t x]
  · have h0 := hflux x t
    rw [kdvFluxResidual_eq_convective (((hreg t).differentiable (by norm_num)).differentiableAt) _]
      at h0
    linarith

/-! ### 2. Fornberg–Whitham single KdV soliton -/

/-- Exact Fornberg–Whitham single-soliton profile
$u(x, t) = 3 \bigl(a / \cosh(a(x + x_0)/2 - a^3 t / 2)\bigr)^2$. -/
@[nolint defsWithUnderscore]
def kdvSingleSoliton (a x₀ x t : ℝ) : ℝ :=
  3 * (a / Real.cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2)) ^ 2

/-- Definitional formula for `kdvSingleSoliton`. -/
lemma kdvSingleSoliton_def (a x₀ : ℝ) :
    kdvSingleSoliton a x₀ = fun x t ↦
      3 * (a / Real.cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2)) ^ 2 := by rfl

/-- Pointwise evaluation of `kdvSingleSoliton`. -/
@[simp, grind =] lemma kdvSingleSoliton_apply (a x₀ x t : ℝ) :
    kdvSingleSoliton a x₀ x t =
      3 * (a / Real.cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2)) ^ 2 := by rfl

/-- Exact identification of `kdvSingleSoliton a x₀ x t` with `TauCeti.kdvSoliton 1 1 (a / 2) (-x₀)`
evaluated at `(t, x)`. -/
theorem kdvSingleSoliton_eq_kdvSoliton (a x₀ x t : ℝ) :
    kdvSingleSoliton a x₀ x t = TauCeti.kdvSoliton 1 1 (a / 2) (-x₀) t x := by
  rw [kdvSingleSoliton_apply, PaperLib.PDE.kdvSoliton_def]
  dsimp only
  rw [show (a / 2) * (x - 4 * 1 * (a / 2) ^ 2 * t - -x₀) =
      a * (x + x₀) / 2 - a ^ 3 * t / 2 by ring,
    div_eq_mul_inv]
  ring

/-- Joint $C^\infty$ smoothness of `(x, t) ↦ kdvSingleSoliton a x₀ x t` on $\mathbb{R}^2$. -/
theorem contDiff_kdvSingleSoliton (a x₀ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (kdvSingleSoliton a x₀)) := by
  rw [show Function.uncurry (kdvSingleSoliton a x₀) = fun p : ℝ × ℝ ↦
    Function.uncurry (TauCeti.kdvSoliton 1 1 (a / 2) (-x₀)) (p.2, p.1) from
    funext fun ⟨x, t⟩ ↦ kdvSingleSoliton_eq_kdvSoliton a x₀ x t]
  exact (PaperLib.PDE.contDiff_kdvSoliton 1 1 (a / 2) (-x₀)).comp
    (contDiff_snd.prodMk contDiff_fst)

/-- At initial time `t = 0`, `kdvSingleSoliton a x₀` attains its peak `3 * a ^ 2` at `x = -x₀`. -/
theorem kdvSingleSoliton_neg_self_zero (a x₀ : ℝ) :
    kdvSingleSoliton a x₀ (-x₀) 0 = 3 * a ^ 2 := by simp [kdvSingleSoliton_apply]

/-- Nonnegativity of `kdvSingleSoliton a x₀ x t` across all parameters and coordinates. -/
theorem kdvSingleSoliton_nonneg (a x₀ x t : ℝ) : 0 ≤ kdvSingleSoliton a x₀ x t := by
  rw [kdvSingleSoliton_apply]; positivity

/-- Global amplitude bound `kdvSingleSoliton a x₀ x t ≤ 3 * a ^ 2` across space-time. -/
theorem kdvSingleSoliton_le (a x₀ x t : ℝ) : kdvSingleSoliton a x₀ x t ≤ 3 * a ^ 2 := by
  rw [kdvSingleSoliton_apply, div_pow]
  have hc : 1 ≤ Real.cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2) ^ 2 := by
    nlinarith [Real.one_le_cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2)]
  linarith [div_le_self (sq_nonneg a) hc]

/-- `kdvSingleSoliton a x₀` is a global classical solution of the convective KdV equation
$\partial_t u + \partial_x^3 u + u \partial_x u = 0$ (`TauCeti.IsKdVSolution 1 1`). -/
theorem isKdVSolution_kdvSingleSoliton (a x₀ : ℝ) :
    TauCeti.IsKdVSolution 1 1 (fun t x ↦ kdvSingleSoliton a x₀ x t) := by
  rw [show (fun t x ↦ kdvSingleSoliton a x₀ x t) = TauCeti.kdvSoliton 1 1 (a / 2) (-x₀) from
    funext₂ fun t x ↦ kdvSingleSoliton_eq_kdvSoliton a x₀ x t]
  exact PaperLib.PDE.isKdVSolution_kdvSoliton one_ne_zero

/-- Vanishing of the `p = 1 / 2` flux-form KdV residual on `kdvSingleSoliton`. -/
theorem kdvFluxResidual_half_kdvSingleSoliton (a x₀ x t : ℝ) :
    kdvFluxResidual (1 / 2) (kdvSingleSoliton a x₀) x t = 0 := by
  simpa using
    (isKdVSolution_one_iff_kdvFluxResidual.mp (isKdVSolution_kdvSingleSoliton a x₀)).2.2 x t

/-- Closed-form expression for the `p = 1` flux-form residual on `kdvSingleSoliton a x₀`. -/
theorem kdvFluxResidual_one_kdvSingleSoliton (a x₀ x t : ℝ) :
    kdvFluxResidual 1 (kdvSingleSoliton a x₀) x t =
      -9 * a ^ 5 * (Real.cosh (a * (x + x₀) / 2 - a ^ 3 * t / 2))⁻¹ ^ 4 *
        Real.tanh (a * (x + x₀) / 2 - a ^ 3 * t / 2) := by
  set θ := a * (x + x₀) / 2 - a ^ 3 * t / 2
  have hθ : HasDerivAt (fun y ↦ a * (y + x₀) / 2 - a ^ 3 * t / 2) (a / 2) x := by
    simpa using ((((hasDerivAt_id x).add_const x₀).const_mul a).div_const 2).sub_const
      (a ^ 3 * t / 2)
  have hS : HasDerivAt (fun y ↦ (Real.cosh (a * (y + x₀) / 2 - a ^ 3 * t / 2))⁻¹)
      ((-Real.tanh θ * (Real.cosh θ)⁻¹) * (a / 2)) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_inv_cosh θ).comp x hθ
  have hu : HasDerivAt (fun y ↦ kdvSingleSoliton a x₀ y t)
      (-3 * a ^ 3 * Real.tanh θ * (Real.cosh θ)⁻¹ ^ 2) x := by
    rw [show (fun y ↦ kdvSingleSoliton a x₀ y t) = fun y ↦
      (3 * a ^ 2) * (Real.cosh (a * (y + x₀) / 2 - a ^ 3 * t / 2))⁻¹ ^ 2 from funext fun y ↦ by
      rw [kdvSingleSoliton_apply, div_eq_mul_inv]; ring]
    exact ((hS.fun_pow 2).const_mul (3 * a ^ 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hsub := kdvFluxResidual_sub_kdvFluxResidual hu.differentiableAt 1 (1 / 2)
  rw [kdvFluxResidual_half_kdvSingleSoliton, sub_zero, hu.deriv, kdvSingleSoliton_apply,
    div_eq_mul_inv] at hsub
  rw [hsub]; ring

/-- On the paper's benchmark parameter domain (`a = 10 ∈ [10, 25]`, `x₀ = 0 ∈ [-1, 1]`,
`x = 1 / 10 ∈ [-1, 1]`, `t = 0 ∈ [0, 1 / 1000]`), `kdvFluxResidual 1 (kdvSingleSoliton 10 0)` is
strictly negative. -/
theorem kdvFluxResidual_one_kdvSingleSoliton_lt_zero :
    (10 : ℝ) ∈ Set.Icc 10 25 ∧ (0 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (1 / 10 : ℝ) ∈ Set.Icc (-1) 1 ∧ (0 : ℝ) ∈ Set.Icc 0 (1 / 1000) ∧
      kdvFluxResidual 1 (kdvSingleSoliton 10 0) (1 / 10) 0 < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [kdvFluxResidual_one_kdvSingleSoliton,
    show (10 : ℝ) * (1 / 10 + 0) / 2 - 10 ^ 3 * 0 / 2 = 1 / 2 by norm_num]
  have htanh : 0 < Real.tanh (1 / 2) := by rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]; norm_num
  have hc : 0 < (Real.cosh (1 / 2))⁻¹ ^ 4 := by positivity
  nlinarith

/-- Non-vanishing of `kdvFluxResidual 1 (kdvSingleSoliton 10 0) (1 / 10) 0` on the paper's
benchmark domain. -/
theorem kdvFluxResidual_one_kdvSingleSoliton_ne_zero :
    kdvFluxResidual 1 (kdvSingleSoliton 10 0) (1 / 10) 0 ≠ 0 :=
  kdvFluxResidual_one_kdvSingleSoliton_lt_zero.2.2.2.2.ne

/-! ### 3. Yoneyama two-soliton KdV interaction and Hirota bilinear theory -/

/-- Traveling-wave phase $\phi(x, t) = a (x + x_0) - 4 a^3 t$ of each constituent soliton mode. -/
@[nolint defsWithUnderscore]
def kdvTwoSolitonPhase (a x₀ x t : ℝ) : ℝ := a * (x + x₀) - 4 * a ^ 3 * t

/-- Definitional formula for `kdvTwoSolitonPhase`. -/
lemma kdvTwoSolitonPhase_def (a x₀ : ℝ) :
    kdvTwoSolitonPhase a x₀ = fun x t ↦ a * (x + x₀) - 4 * a ^ 3 * t := by rfl

/-- Pointwise evaluation of `kdvTwoSolitonPhase`. -/
@[simp, grind =] lemma kdvTwoSolitonPhase_apply (a x₀ x t : ℝ) :
    kdvTwoSolitonPhase a x₀ x t = a * (x + x₀) - 4 * a ^ 3 * t := by rfl

/-- Hirota tau denominator $f(x, t) = a_1 \cosh \phi_1 \cosh \phi_2 - a_2 \sinh \phi_1 \sinh \phi_2$
of the Yoneyama two-soliton KdV profile. -/
@[nolint defsWithUnderscore]
def kdvTwoSolitonTau (a₁ a₂ x₀₁ x₀₂ x t : ℝ) : ℝ :=
  a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) -
    a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) * Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t)

/-- Definitional formula for `kdvTwoSolitonTau`. -/
lemma kdvTwoSolitonTau_def (a₁ a₂ x₀₁ x₀₂ : ℝ) :
    kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ = fun x t ↦
      a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) -
        a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
          Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t) := by rfl

/-- Pointwise evaluation of `kdvTwoSolitonTau`. -/
@[simp, grind =] lemma kdvTwoSolitonTau_apply (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t =
      a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) -
        a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
          Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t) := by rfl

/-- Decomposition of `kdvTwoSolitonTau` into $\cosh(\phi_1 + \phi_2)$ and
$\cosh(\phi_1 - \phi_2)$. -/
theorem kdvTwoSolitonTau_eq_add_cosh (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t =
      ((a₁ - a₂) / 2) *
          Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t + kdvTwoSolitonPhase a₂ x₀₂ x t) +
        ((a₁ + a₂) / 2) *
          Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t - kdvTwoSolitonPhase a₂ x₀₂ x t) := by
  rw [kdvTwoSolitonTau_apply, Real.cosh_add, Real.cosh_sub]; ring

/-- Uniform lower bound `a₁ ≤ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t` whenever `|a₂| ≤ a₁`. -/
theorem le_kdvTwoSolitonTau {a₁ a₂ : ℝ} (ha₂ : |a₂| ≤ a₁) (x₀₁ x₀₂ x t : ℝ) :
    a₁ ≤ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha₂
  rw [kdvTwoSolitonTau_eq_add_cosh]
  nlinarith [Real.one_le_cosh (kdvTwoSolitonPhase a₁ x₀₁ x t + kdvTwoSolitonPhase a₂ x₀₂ x t),
    Real.one_le_cosh (kdvTwoSolitonPhase a₁ x₀₁ x t - kdvTwoSolitonPhase a₂ x₀₂ x t)]

/-- Strict global positivity of `kdvTwoSolitonTau` on $\mathbb{R}^2$ whenever `0 < a₁` and
`|a₂| ≤ a₁`. -/
theorem kdvTwoSolitonTau_pos {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : |a₂| ≤ a₁) (x₀₁ x₀₂ x t : ℝ) :
    0 < kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t :=
  ha₁.trans_le (le_kdvTwoSolitonTau ha₂ x₀₁ x₀₂ x t)

/-- Global positivity of `kdvTwoSolitonTau` across the paper's benchmark parameter domain
`a₁ ∈ [10, 25]`, `χ ∈ [1 / 2, 1]`, `a₂ = χ * a₁`. -/
theorem kdvTwoSolitonTau_pos_of_mem_Icc {a₁ χ : ℝ} (ha₁ : a₁ ∈ Set.Icc 10 25)
    (hχ : χ ∈ Set.Icc (1 / 2) 1) (x₀₁ x₀₂ x t : ℝ) :
    0 < kdvTwoSolitonTau a₁ (χ * a₁) x₀₁ x₀₂ x t :=
  kdvTwoSolitonTau_pos (by linarith [ha₁.1])
    (abs_le.mpr ⟨by nlinarith [ha₁.1, hχ.1], by nlinarith [ha₁.1, hχ.2]⟩) x₀₁ x₀₂ x t

/-- Repaired Yoneyama (1984) exact two-soliton profile
$\frac{2 a_2^2 (a_1^2 - a_2^2) \sinh^2 \phi_1 + 2 a_1^2 (a_1^2 - a_2^2) \cosh^2 \phi_2}
{(a_1 \cosh \phi_1 \cosh \phi_2 - a_2 \sinh \phi_1 \sinh \phi_2)^2}$. -/
@[nolint defsWithUnderscore]
def kdvTwoSoliton (a₁ a₂ x₀₁ x₀₂ x t : ℝ) : ℝ :=
  (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) ^ 2 +
      2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) ^ 2) /
    (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2

/-- Definitional formula for `kdvTwoSoliton`. -/
lemma kdvTwoSoliton_def (a₁ a₂ x₀₁ x₀₂ : ℝ) :
    kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ = fun x t ↦
      (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) ^ 2 +
          2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) ^ 2) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2 := by rfl

/-- Pointwise evaluation of `kdvTwoSoliton`. -/
@[simp, grind =] lemma kdvTwoSoliton_apply (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ x t =
      (2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) ^ 2 +
          2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) ^ 2) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2 := by rfl

/-- Joint $C^\infty$ smoothness of `kdvTwoSolitonTau`. -/
theorem contDiff_kdvTwoSolitonTau (a₁ a₂ x₀₁ x₀₂ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂)) := by
  have hφ (a x₀ : ℝ) : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ kdvTwoSolitonPhase a x₀ p.1 p.2) := by
    simp only [kdvTwoSolitonPhase_apply]; fun_prop
  change ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦
    a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ p.1 p.2) *
        Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ p.1 p.2) -
      a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ p.1 p.2) *
        Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ p.1 p.2)
  exact ((contDiff_const.mul (Real.contDiff_cosh.comp (hφ a₁ x₀₁))).mul
    (Real.contDiff_cosh.comp (hφ a₂ x₀₂))).sub
    ((contDiff_const.mul (Real.contDiff_sinh.comp (hφ a₁ x₀₁))).mul
      (Real.contDiff_sinh.comp (hφ a₂ x₀₂)))

/-- Joint $C^\infty$ smoothness of `kdvTwoSoliton` whenever `0 < a₁` and `|a₂| ≤ a₁`. -/
theorem contDiff_kdvTwoSoliton {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : |a₂| ≤ a₁) (x₀₁ x₀₂ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (kdvTwoSoliton a₁ a₂ x₀₁ x₀₂)) := by
  have hφ (a x₀ : ℝ) : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ kdvTwoSolitonPhase a x₀ p.1 p.2) := by
    simp only [kdvTwoSolitonPhase_apply]; fun_prop
  exact ((contDiff_const.mul ((Real.contDiff_sinh.comp (hφ a₁ x₀₁)).pow 2)).add
    (contDiff_const.mul ((Real.contDiff_cosh.comp (hφ a₂ x₀₂)).pow 2))).div
    ((contDiff_kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂).pow 2)
    fun p ↦ pow_ne_zero 2 (kdvTwoSolitonTau_pos ha₁ ha₂ x₀₁ x₀₂ p.1 p.2).ne'

private lemma contDiff_deriv_fst {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ⊤ (Function.uncurry g)) :
    ContDiff ℝ ⊤ (Function.uncurry fun x t ↦ deriv (fun y ↦ g y t) x) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun y ↦ g y t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨x, t⟩
    have hF := ((hg.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
    exact (hF.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
  rw [heq]
  exact (hg.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

/-- Spatial `HasDerivAt` formula for `y ↦ Real.cosh (kdvTwoSolitonPhase a x₀ y t)` at `x`. -/
theorem hasDerivAt_cosh_phase_x (a x₀ x t : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (kdvTwoSolitonPhase a x₀ y t))
      (Real.sinh (kdvTwoSolitonPhase a x₀ x t) * a) x := by
  have hp : HasDerivAt (fun y ↦ kdvTwoSolitonPhase a x₀ y t) a x := by
    simp only [kdvTwoSolitonPhase_apply]
    simpa using (((hasDerivAt_id x).add_const x₀).const_mul a).sub_const (4 * a ^ 3 * t)
  simpa only [Function.comp_def] using (Real.hasDerivAt_cosh _).comp x hp

/-- Spatial `HasDerivAt` formula for `y ↦ Real.sinh (kdvTwoSolitonPhase a x₀ y t)` at `x`. -/
theorem hasDerivAt_sinh_phase_x (a x₀ x t : ℝ) :
    HasDerivAt (fun y ↦ Real.sinh (kdvTwoSolitonPhase a x₀ y t))
      (Real.cosh (kdvTwoSolitonPhase a x₀ x t) * a) x := by
  have hp : HasDerivAt (fun y ↦ kdvTwoSolitonPhase a x₀ y t) a x := by
    simp only [kdvTwoSolitonPhase_apply]
    simpa using (((hasDerivAt_id x).add_const x₀).const_mul a).sub_const (4 * a ^ 3 * t)
  simpa only [Function.comp_def] using (Real.hasDerivAt_sinh _).comp x hp

/-- Temporal `HasDerivAt` formula for `s ↦ Real.cosh (kdvTwoSolitonPhase a x₀ x s)` at `t`. -/
theorem hasDerivAt_cosh_phase_t (a x₀ x t : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (kdvTwoSolitonPhase a x₀ x s))
      (Real.sinh (kdvTwoSolitonPhase a x₀ x t) * (-4 * a ^ 3)) t := by
  have hp : HasDerivAt (fun s ↦ kdvTwoSolitonPhase a x₀ x s) (-4 * a ^ 3) t := by
    simp only [kdvTwoSolitonPhase_apply]
    exact ((hasDerivAt_const t (a * (x + x₀))).fun_sub
      ((hasDerivAt_id t).const_mul (4 * a ^ 3))).congr_deriv (by ring)
  simpa only [Function.comp_def] using (Real.hasDerivAt_cosh _).comp t hp

/-- Temporal `HasDerivAt` formula for `s ↦ Real.sinh (kdvTwoSolitonPhase a x₀ x s)` at `t`. -/
theorem hasDerivAt_sinh_phase_t (a x₀ x t : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (kdvTwoSolitonPhase a x₀ x s))
      (Real.cosh (kdvTwoSolitonPhase a x₀ x t) * (-4 * a ^ 3)) t := by
  have hp : HasDerivAt (fun s ↦ kdvTwoSolitonPhase a x₀ x s) (-4 * a ^ 3) t := by
    simp only [kdvTwoSolitonPhase_apply]
    exact ((hasDerivAt_const t (a * (x + x₀))).fun_sub
      ((hasDerivAt_id t).const_mul (4 * a ^ 3))).congr_deriv (by ring)
  simpa only [Function.comp_def] using (Real.hasDerivAt_sinh _).comp t hp

/-- Spatial `HasDerivAt` formula for `y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t` at `x`. -/
theorem hasDerivAt_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    HasDerivAt (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t)
      ((a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
        Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t)) x := by
  simp only [kdvTwoSolitonTau_apply]
  exact ((((hasDerivAt_cosh_phase_x a₁ x₀₁ x t).const_mul a₁).fun_mul
      (hasDerivAt_cosh_phase_x a₂ x₀₂ x t)).fun_sub
    (((hasDerivAt_sinh_phase_x a₁ x₀₁ x t).const_mul a₂).fun_mul
      (hasDerivAt_sinh_phase_x a₂ x₀₂ x t))).congr_deriv (by ring)

/-- First spatial derivative of the Hirota tau function `kdvTwoSolitonTau`. -/
theorem deriv_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    deriv (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x =
      (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
        Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) :=
  (hasDerivAt_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ x t).deriv

private lemma hasDerivAt_deriv_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ z t) y)
      ((a₁ ^ 2 - a₂ ^ 2) *
        (a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) +
          a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t))) x := by
  simp_rw [deriv_kdvTwoSolitonTau_x]
  exact (((hasDerivAt_sinh_phase_x a₁ x₀₁ x t).const_mul (a₁ ^ 2 - a₂ ^ 2)).fun_mul
    (hasDerivAt_cosh_phase_x a₂ x₀₂ x t)).congr_deriv (by ring)

/-- Second spatial derivative of the Hirota tau function `kdvTwoSolitonTau`. -/
theorem iteratedDeriv_two_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x =
      (a₁ ^ 2 - a₂ ^ 2) *
        (a₁ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) +
          a₂ * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t)) := by
  rw [congr_fun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one]
  exact (hasDerivAt_deriv_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ x t).deriv

/-- Third spatial derivative of the Hirota tau function `kdvTwoSolitonTau`. -/
theorem iteratedDeriv_three_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    iteratedDeriv 3 (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x =
      (a₁ ^ 2 - a₂ ^ 2) *
        ((a₁ ^ 2 + a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) +
          2 * a₁ * a₂ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t)) := by
  rw [congr_fun (iteratedDeriv_succ (n := 2)) x,
    funext fun y ↦ iteratedDeriv_two_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ y t]
  exact ((((((hasDerivAt_cosh_phase_x a₁ x₀₁ x t).const_mul a₁).fun_mul
        (hasDerivAt_cosh_phase_x a₂ x₀₂ x t)).fun_add
      (((hasDerivAt_sinh_phase_x a₁ x₀₁ x t).const_mul a₂).fun_mul
        (hasDerivAt_sinh_phase_x a₂ x₀₂ x t))).const_mul (a₁ ^ 2 - a₂ ^ 2)).congr_deriv
      (by ring)).deriv

private lemma iteratedDeriv_four_kdvTwoSolitonTau_x (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    iteratedDeriv 4 (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x =
      (a₁ ^ 2 - a₂ ^ 2) *
        (a₁ * (a₁ ^ 2 + 3 * a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) +
          a₂ * (3 * a₁ ^ 2 + a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t)) := by
  rw [congr_fun (iteratedDeriv_succ (n := 3)) x,
    funext fun y ↦ iteratedDeriv_three_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ y t]
  exact ((((((hasDerivAt_sinh_phase_x a₁ x₀₁ x t).const_mul (a₁ ^ 2 + a₂ ^ 2)).fun_mul
        (hasDerivAt_cosh_phase_x a₂ x₀₂ x t)).fun_add
      (((hasDerivAt_cosh_phase_x a₁ x₀₁ x t).const_mul (2 * a₁ * a₂)).fun_mul
        (hasDerivAt_sinh_phase_x a₂ x₀₂ x t))).const_mul (a₁ ^ 2 - a₂ ^ 2)).congr_deriv
      (by ring)).deriv

/-- Temporal `HasDerivAt` formula for `s ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x s` at `t`. -/
theorem hasDerivAt_kdvTwoSolitonTau_t (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    HasDerivAt (fun s ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x s)
      (-4 * (a₁ ^ 2 - a₂ ^ 2) *
        ((a₁ ^ 2 + a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) -
          a₁ * a₂ * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t))) t := by
  simp only [kdvTwoSolitonTau_apply]
  exact ((((hasDerivAt_cosh_phase_t a₁ x₀₁ x t).const_mul a₁).fun_mul
      (hasDerivAt_cosh_phase_t a₂ x₀₂ x t)).fun_sub
    (((hasDerivAt_sinh_phase_t a₁ x₀₁ x t).const_mul a₂).fun_mul
      (hasDerivAt_sinh_phase_t a₂ x₀₂ x t))).congr_deriv (by ring)

private lemma deriv_deriv_kdvTwoSolitonTau_xt (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y s) x) t =
      -4 * (a₁ ^ 2 - a₂ ^ 2) *
        (a₁ ^ 3 * Real.cosh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) +
          a₂ ^ 3 * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) *
            Real.sinh (kdvTwoSolitonPhase a₂ x₀₂ x t)) := by
  simp_rw [deriv_kdvTwoSolitonTau_x]
  exact ((((hasDerivAt_sinh_phase_t a₁ x₀₁ x t).const_mul (a₁ ^ 2 - a₂ ^ 2)).fun_mul
    (hasDerivAt_cosh_phase_t a₂ x₀₂ x t)).congr_deriv (by ring)).deriv

/-- Hirota second-logarithmic-derivative representation
$u = 2 (f_{xx} f - f_x^2) / f^2$ of `kdvTwoSoliton` in terms of `f = kdvTwoSolitonTau`. -/
theorem kdvTwoSoliton_eq_hirota_quotient (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ x t =
      2 * (iteratedDeriv 2 (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x *
            kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t -
          deriv (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x ^ 2) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2 := by
  rw [kdvTwoSoliton_apply, iteratedDeriv_two_kdvTwoSolitonTau_x, deriv_kdvTwoSolitonTau_x]
  congr 1; rw [kdvTwoSolitonTau_apply]
  have h₁ := Real.cosh_sq_sub_sinh_sq (kdvTwoSolitonPhase a₁ x₀₁ x t)
  have h₂ := Real.cosh_sq_sub_sinh_sq (kdvTwoSolitonPhase a₂ x₀₂ x t)
  linear_combination
    -2 * a₁ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.cosh (kdvTwoSolitonPhase a₂ x₀₂ x t) ^ 2 * h₁ -
      2 * a₂ ^ 2 * (a₁ ^ 2 - a₂ ^ 2) * Real.sinh (kdvTwoSolitonPhase a₁ x₀₁ x t) ^ 2 * h₂

/-- Representation of `kdvTwoSoliton` as $\partial_x (2 \partial_x f / f)$ whenever `0 < a₁` and
`|a₂| ≤ a₁`. -/
theorem kdvTwoSoliton_eq_deriv_logDeriv {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : |a₂| ≤ a₁)
    (x₀₁ x₀₂ x t : ℝ) :
    kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ x t =
      deriv (fun y ↦ 2 * deriv (fun z ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ z t) y /
        kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x := by
  have hf_ne := (kdvTwoSolitonTau_pos ha₁ ha₂ x₀₁ x₀₂ x t).ne'
  have hquot : HasDerivAt (fun y ↦ 2 * deriv (fun z ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ z t) y /
      kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t)
      (2 * (iteratedDeriv 2 (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x *
            kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t -
          deriv (fun y ↦ kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ y t) x ^ 2) /
        (kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂ x t) ^ 2) x :=
    (((hasDerivAt_deriv_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ x t).const_mul 2).fun_div
      (hasDerivAt_kdvTwoSolitonTau_x a₁ a₂ x₀₁ x₀₂ x t) hf_ne).congr_deriv
      (by rw [iteratedDeriv_two_kdvTwoSolitonTau_x, deriv_kdvTwoSolitonTau_x]; ring)
  rw [kdvTwoSoliton_eq_hirota_quotient, hquot.deriv]

/-- **General Hirota bilinear potential identity.** For every jointly $C^\infty$ positive profile
`f : ℝ → ℝ → ℝ`, setting $w = 2 f_x / f$ and $u = w_x$ yields
$w_t + 3 u^2 + u_{xx} = 2 (f (f_{xt} + f_{xxxx}) - f_x f_t - 4 f_{xxx} f_x + 3 f_{xx}^2) / f^2$. -/
theorem hirotaPotential_residual_eq {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (hpos : ∀ x t : ℝ, 0 < f x t) (x t : ℝ) :
    let w : ℝ → ℝ → ℝ := fun y s ↦ 2 * deriv (fun z ↦ f z s) y / f y s
    let u : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ w z s) y
    deriv (fun s ↦ w x s) t + 3 * (u x t) ^ 2 + iteratedDeriv 2 (fun y ↦ u y t) x =
      2 * (f x t * (deriv (fun s ↦ deriv (fun y ↦ f y s) x) t +
              iteratedDeriv 4 (fun y ↦ f y t) x) -
            deriv (fun y ↦ f y t) x * deriv (fun s ↦ f x s) t -
            4 * iteratedDeriv 3 (fun y ↦ f y t) x * deriv (fun y ↦ f y t) x +
            3 * iteratedDeriv 2 (fun y ↦ f y t) x ^ 2) /
        (f x t) ^ 2 := by
  intro w u
  let fx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ f z s) y
  let fxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ fx z s) y
  let fxxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ fxx z s) y
  let fxxxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ fxxx z s) y
  have hfx_sm := contDiff_deriv_fst hf
  have hfxx_sm := contDiff_deriv_fst hfx_sm
  have hfxxx_sm := contDiff_deriv_fst hfxx_sm
  have hne (y s : ℝ) : f y s ≠ 0 := (hpos y s).ne'
  have hd_fst {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ⊤ (Function.uncurry g)) (y : ℝ) :
      HasDerivAt (fun z ↦ g z t) (deriv (fun z ↦ g z t) y) y :=
    (((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)).differentiableAt).hasDerivAt
  have hd_snd {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ⊤ (Function.uncurry g)) :
      HasDerivAt (fun s ↦ g x s) (deriv (fun s ↦ g x s) t) t :=
    (((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt).hasDerivAt
  have hwt : deriv (fun s ↦ w x s) t =
      (2 * deriv (fun s ↦ fx x s) t * f x t - 2 * fx x t * deriv (fun s ↦ f x s) t) /
        (f x t) ^ 2 :=
    ((((hd_snd hfx_sm).const_mul 2).fun_div (hd_snd hf) (hne x t)).congr_deriv (by ring)).deriv
  have hu_eq (y : ℝ) : u y t = (2 * fxx y t * f y t - 2 * (fx y t) ^ 2) / (f y t) ^ 2 :=
    (((((hd_fst hfx_sm y).const_mul 2).fun_div (hd_fst hf y) (hne y t))).congr_deriv
      (by ring)).deriv
  have hux_eq (y : ℝ) : deriv (fun z ↦ u z t) y =
      (2 * fxxx y t * (f y t) ^ 2 - 6 * fxx y t * fx y t * f y t + 4 * (fx y t) ^ 3) /
        (f y t) ^ 3 := by
    rw [funext hu_eq]
    exact ((((((hd_fst hfxx_sm y).const_mul 2).fun_mul (hd_fst hf y)).fun_sub
      (((hd_fst hfx_sm y).fun_pow 2).const_mul 2)).fun_div ((hd_fst hf y).fun_pow 2)
      (pow_ne_zero 2 (hne y t))).congr_deriv
      (by simp only [Nat.cast_ofNat]; field_simp [hne y t]; ring)).deriv
  have huxx : iteratedDeriv 2 (fun y ↦ u y t) x =
      (2 * fxxxx x t * (f x t) ^ 3 - (8 * fxxx x t * fx x t + 6 * (fxx x t) ^ 2) * (f x t) ^ 2 +
          24 * fxx x t * (fx x t) ^ 2 * f x t - 12 * (fx x t) ^ 4) /
        (f x t) ^ 4 := by
    rw [congr_fun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one, funext hux_eq]
    exact (((((((hd_fst hfxxx_sm x).const_mul 2).fun_mul ((hd_fst hf x).fun_pow 2)).fun_sub
      ((((hd_fst hfxx_sm x).const_mul 6).fun_mul (hd_fst hfx_sm x)).fun_mul
        (hd_fst hf x))).fun_add (((hd_fst hfx_sm x).fun_pow 3).const_mul 4)).fun_div
      ((hd_fst hf x).fun_pow 3) (pow_ne_zero 3 (hne x t))).congr_deriv
      (by simp only [Nat.cast_ofNat]; field_simp [hne x t]; ring)).deriv
  have hi2 (y : ℝ) : iteratedDeriv 2 (fun z ↦ f z t) y = fxx y t := by
    rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one]
  have hi3 (y : ℝ) : iteratedDeriv 3 (fun z ↦ f z t) y = fxxx y t := by
    rw [congr_fun (iteratedDeriv_succ (n := 2)) y, funext hi2]
  have hi4 : iteratedDeriv 4 (fun z ↦ f z t) x = fxxxx x t := by
    rw [congr_fun (iteratedDeriv_succ (n := 3)) x, funext hi3]
  rw [hwt, hu_eq x, huxx, hi2 x, hi3 x, hi4]
  dsimp only [fx]; field_simp [hne x t]; ring

/-- Vanishing of the Hirota bilinear operator
$f (f_{xt} + f_{xxxx}) - f_x f_t - 4 f_{xxx} f_x + 3 f_{xx}^2 = 0$ on `kdvTwoSolitonTau`. -/
theorem hirotaBilinear_kdvTwoSolitonTau_eq_zero (a₁ a₂ x₀₁ x₀₂ x t : ℝ) :
    let f := kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂
    f x t * (deriv (fun s ↦ deriv (fun y ↦ f y s) x) t + iteratedDeriv 4 (fun y ↦ f y t) x) -
        deriv (fun y ↦ f y t) x * deriv (fun s ↦ f x s) t -
        4 * iteratedDeriv 3 (fun y ↦ f y t) x * deriv (fun y ↦ f y t) x +
        3 * iteratedDeriv 2 (fun y ↦ f y t) x ^ 2 = 0 := by
  intro f; dsimp only [f]
  rw [deriv_deriv_kdvTwoSolitonTau_xt, iteratedDeriv_four_kdvTwoSolitonTau_x,
    deriv_kdvTwoSolitonTau_x, (hasDerivAt_kdvTwoSolitonTau_t a₁ a₂ x₀₁ x₀₂ x t).deriv,
    iteratedDeriv_three_kdvTwoSolitonTau_x, iteratedDeriv_two_kdvTwoSolitonTau_x,
    kdvTwoSolitonTau_apply]
  ring

/-- **Repaired Yoneyama two-soliton theorem (convective form).** For all `a₁ a₂ : ℝ` with `0 < a₁`
and `|a₂| ≤ a₁` and all shifts `x₀₁ x₀₂ : ℝ`, `kdvTwoSoliton a₁ a₂ x₀₁ x₀₂` is a global classical
solution of $\partial_t u + \partial_x^3 u + 6 u \partial_x u = 0$ (`TauCeti.IsKdVSolution 1 6`). -/
theorem isKdVSolution_kdvTwoSoliton {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : |a₂| ≤ a₁) (x₀₁ x₀₂ : ℝ) :
    TauCeti.IsKdVSolution 1 6 (fun t x ↦ kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ x t) := by
  let f := kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂
  let w : ℝ → ℝ → ℝ := fun x t ↦ 2 * deriv (fun y ↦ f y t) x / f x t
  let u : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ w y t) x
  have hf_sm := contDiff_kdvTwoSolitonTau a₁ a₂ x₀₁ x₀₂
  have hf_pos := kdvTwoSolitonTau_pos ha₁ ha₂ x₀₁ x₀₂
  have hw_sm : ContDiff ℝ ⊤ (Function.uncurry w) :=
    (contDiff_const.mul (contDiff_deriv_fst hf_sm)).div hf_sm fun p ↦ (hf_pos p.1 p.2).ne'
  have hu_sm := contDiff_deriv_fst hw_sm
  have hpot (y t : ℝ) :
      deriv (fun s ↦ w y s) t + 3 * (u y t) ^ 2 + iteratedDeriv 2 (fun z ↦ u z t) y = 0 := by
    have hres := hirotaPotential_residual_eq hf_sm hf_pos y t
    dsimp only [w, u] at hres ⊢
    rw [hres, hirotaBilinear_kdvTwoSolitonTau_eq_zero]; simp
  have hu_eq : kdvTwoSoliton a₁ a₂ x₀₁ x₀₂ = u :=
    funext₂ (kdvTwoSoliton_eq_deriv_logDeriv ha₁ ha₂ x₀₁ x₀₂)
  rw [hu_eq]
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def]
  refine ⟨fun t _ x ↦ ((hu_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt,
    fun t _ ↦ (hu_sm.comp (contDiff_id.prodMk contDiff_const)).of_le le_top, fun t _ x ↦ ?_⟩
  have hw_swap : ContDiffAt ℝ (minSmoothness ℝ 2) (fun p : ℝ × ℝ ↦ w p.2 p.1) (t, x) :=
    ((hw_sm.comp (contDiff_snd.prodMk contDiff_fst)).of_le le_top).contDiffAt
  have hcomm : deriv (fun s ↦ u x s) t = deriv (fun y ↦ deriv (fun s ↦ w y s) t) x :=
    deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ w p.2 p.1) hw_swap
  have hut_sm : ContDiff ℝ 3 (fun y ↦ u y t) :=
    (show ContDiff ℝ ⊤ (Function.uncurry u ∘ fun y ↦ (y, t)) from
      hu_sm.comp (contDiff_id.prodMk contDiff_const)).of_le le_top
  have hdu := ((hut_sm.differentiable (by norm_num)).differentiableAt (x := x)).hasDerivAt
  have hdu2 : HasDerivAt (iteratedDeriv 2 (fun z ↦ u z t))
      (iteratedDeriv 3 (fun z ↦ u z t) x) x := by
    rw [congr_fun (iteratedDeriv_succ (n := 2)) x]
    exact ((hut_sm.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt).hasDerivAt
  have hd_rhs : HasDerivAt (fun y ↦ -(3 * (u y t) ^ 2 + iteratedDeriv 2 (fun z ↦ u z t) y))
      (-(6 * u x t * deriv (fun y ↦ u y t) x + iteratedDeriv 3 (fun z ↦ u z t) x)) x :=
    ((((hdu.fun_pow 2).const_mul 3).fun_add hdu2).neg).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  rw [hcomm, show (fun y ↦ deriv (fun s ↦ w y s) t) =
      fun y ↦ -(3 * (u y t) ^ 2 + iteratedDeriv 2 (fun z ↦ u z t) y) from
      funext fun y ↦ by linarith [hpot y t], hd_rhs.deriv]
  ring

/-- **Repaired Yoneyama two-soliton theorem (flux form).** For all `a₁ a₂ : ℝ` with `0 < a₁` and
`|a₂| ≤ a₁`, the `p = 3` flux-form KdV residual of `kdvTwoSoliton` vanishes identically. -/
theorem kdvFluxResidual_three_kdvTwoSoliton {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : |a₂| ≤ a₁)
    (x₀₁ x₀₂ x t : ℝ) :
    kdvFluxResidual 3 (kdvTwoSoliton a₁ a₂ x₀₁ x₀₂) x t = 0 := by
  have h := (isKdVSolution_one_iff_kdvFluxResidual.mp
    (isKdVSolution_kdvTwoSoliton ha₁ ha₂ x₀₁ x₀₂)).2.2 x t
  norm_num at h; exact h

end Papers.arxiv_2205_10573

end
