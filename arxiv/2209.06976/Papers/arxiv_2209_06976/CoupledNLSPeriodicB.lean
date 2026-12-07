module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06976.Defs
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod

import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.HyperbolicCalculus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superposed Periodic Solutions XV–XXII and Hyperbolic Limits of Coupled Nonlocal NLS

This module formalizes Solutions XV–XXII of Section 2.2 (Eqs. `(2.60)`–`(2.27a)`) of
Khare–Saxena (`arXiv:2209.06976v1`) for `IsCoupledNonlocalNLS` with modulus `k : ℝ` (`m = k ^ 2`),
their superposed kink/pulse rewritings via `QuarterPeriod`, their `k → 1⁻` hyperbolic limits
(`𝓝[<] (1 : ℝ)`) to Hyperbolic Solutions I–IV, and rational non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2209_06976.solutionXV_isCoupledNonlocalNLS`, `solutionXV_superposition`,
  `solutionXV_tendsto_hyperbolicIII`, `solutionXV_witness`: Solution XV (`(2.60)`–`(2.62a)`).
* `Papers.arxiv_2209_06976.solutionXVI_isCoupledNonlocalNLS`, `solutionXVI_superposition`,
  `solutionXVI_tendsto_hyperbolicII`, `solutionXVI_witness`: Solution XVI (`(2.40)`–`(2.42a)`).
* `Papers.arxiv_2209_06976.solutionXVII_isCoupledNonlocalNLS`, `solutionXVII_superposition`,
  `solutionXVII_tendsto_hyperbolicII`, `solutionXVII_witness`: Solution XVII (`(2.46)`–`(2.48a)`).
* `Papers.arxiv_2209_06976.solutionXVIII_isCoupledNonlocalNLS`, `solutionXVIII_superposition`,
  `solutionXVIII_tendsto_hyperbolicIV`, `solutionXVIII_witness`:
  Solution XVIII (`(2.43)`–`(2.45a)`).
* `Papers.arxiv_2209_06976.solutionXIX_isCoupledNonlocalNLS`, `solutionXIX_superposition`,
  `solutionXIX_tendsto_hyperbolicIV`, `solutionXIX_witness`: Solution XIX (`(2.57)`–`(2.59a)`).
* `Papers.arxiv_2209_06976.solutionXX_isCoupledNonlocalNLS`, `solutionXX_superposition`,
  `solutionXX_superposition_coupling`, `solutionXX_tendsto_hyperbolicI`,
  `solutionXX_witness`: Solution XX (`(2.50)`–`(2.53a)`).
* `Papers.arxiv_2209_06976.solutionXXI_isCoupledNonlocalNLS`, `solutionXXI_superposition`,
  `solutionXXI_not_valid_at_one`, `solutionXXI_hyperbolic_ansatz_not_nls`,
  `solutionXXI_witness`: Solution XXI (`(2.19)`–`(2.21a)`).
* `Papers.arxiv_2209_06976.solutionXXII_isCoupledNonlocalNLS`, `solutionXXII_superposition`,
  `solutionXXII_not_valid_at_one`, `solutionXXII_hyperbolic_ansatz_not_nls`,
  `solutionXXII_witness`: Solution XXII (`(2.25)`–`(2.27a)`).

## Source correspondence

* `main.tex` (v1), Section 2.2:
  - Eqs. `(2.60)`–`(2.62a)` and Hyperbolic Limit: Solution XV.
  - Eqs. `(2.40)`–`(2.42a)`: Solution XVI.
  - Eqs. `(2.46)`–`(2.48a)` and Hyperbolic Limit: Solution XVII.
  - Eqs. `(2.43)`–`(2.45a)`: Solution XVIII.
  - Eqs. `(2.57)`–`(2.59a)` and Hyperbolic Limit: Solution XIX.
  - Eqs. `(2.50)`–`(2.53a)` and Hyperbolic Limit: Solution XX.
  - Eqs. `(2.19)`–`(2.21a)`: Solution XXI.
  - Eqs. `(2.25)`–`(2.27a)`: Solution XXII.

## Formalization Notes

* Eq. `(2.61)` (Solution XV): swaps `g_{22} A^2` and `g_{21} D^2` and misprints the
  polynomials for `g_{12} D^2` and `g_{22} D^2`.
* Eq. `(2.41)` (Solution XVI): misprints `g_{12} D^2`, `g_{22} D^2`, and `g_{21} A^2`
  (while `g_{11} A^2` is exact); Eq. `(2.42)` reverses the difference sign
  (`dn(βx + Δ) - dn(βx - Δ)`).
* Eq. `(2.47)` (Solution XVII): misprints the coupling polynomials for `g_{11} A^2` and
  `g_{21} A^2` (while `g_{12} D^2` and `g_{22} D^2` are exact).
* Eq. `(2.44)` (Solution XVIII): ONLY the sign of `m(1 + B)g_{22} D^2` is misprinted
  (`+` instead of `-`); `m(1 + B)g_{11} A^2`, `m(1 + B)g_{12} D^2`, and `m(1 + B)g_{21} A^2`
  in `(2.44)` are algebraically exact.
* Eq. `(2.20)` (Solution XXI): omits `(1 - m)` on the LHS of `g_{11} A^2`, misprints the
  polynomial in `g_{11} A^2`, and reverses signs in `g_{12} D^2`, `g_{21} A^2`, and `g_{22} D^2`.
* Eq. `(2.26)` (Solution XXII): misprints `g_{11} A^2`, `g_{21} A^2`, and `g_{22} D^2`,
  and flips the sign of `(1 - m)(B + 1)g_{12} D^2` (`-6[1 - (1 - m)(1 + B)^2]\beta^2` vs.
  exact `+6[1 - (1 - m)(1 + B)^2]\beta^2`); Eq. `(2.27a)` prints
  `cn(βx - Δ) - cn(βx - Δ)` instead of `cn(βx - Δ) - cn(βx + Δ)`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real Filter Topology TauCeti.Real

/-! ### Private helpers for rational Jacobi elliptic profiles and scaled ODE reductions -/

private noncomputable def profCn (k B ξ : ℝ) : ℝ := jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)
private noncomputable def profDn (k B ξ : ℝ) : ℝ := jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)
private noncomputable def profSn (k B ξ : ℝ) : ℝ := jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2)
private noncomputable def profSd (k B ξ : ℝ) : ℝ :=
  jacobiSn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)
private noncomputable def profSc (k B ξ : ℝ) : ℝ :=
  jacobiSn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)
private noncomputable def profCd (k B ξ : ℝ) : ℝ :=
  jacobiCn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)

private lemma denom_ne_zero {B : ℝ} (hB : 0 < B) (k ξ : ℝ) : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by
  have hc : 0 ≤ jacobiCn k ξ ^ 2 := sq_nonneg _; positivity

private lemma profCn_neg (k B ξ : ℝ) : profCn k B (-ξ) = 1 * profCn k B ξ := by
  simp only [profCn, jacobiCn_neg, one_mul]
private lemma profDn_neg (k B ξ : ℝ) : profDn k B (-ξ) = 1 * profDn k B ξ := by
  simp only [profDn, jacobiDn_neg, jacobiCn_neg, one_mul]
private lemma profSn_neg (k B ξ : ℝ) : profSn k B (-ξ) = (-1) * profSn k B ξ := by
  simp only [profSn, jacobiSn_neg, jacobiCn_neg]; ring
private lemma profSd_neg (k B ξ : ℝ) : profSd k B (-ξ) = (-1) * profSd k B ξ := by
  simp only [profSd, jacobiSn_neg, jacobiDn_neg, jacobiCn_neg]; ring
private lemma profSc_neg (k B ξ : ℝ) : profSc k B (-ξ) = (-1) * profSc k B ξ := by
  simp only [profSc, jacobiSn_neg, jacobiCn_neg]; ring
private lemma profCd_neg (k B ξ : ℝ) : profCd k B (-ξ) = 1 * profCd k B ξ := by
  simp only [profCd, jacobiCn_neg, jacobiDn_neg]; ring

private lemma profCn_sq (k B ξ : ℝ) :
    profCn k B ξ ^ 2 = jacobiCn k ξ ^ 2 / (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  simp only [profCn, div_pow]; ring

private lemma profDn_sq {k : ℝ} (hk : k ^ 2 < 1) (B ξ : ℝ) :
    profDn k B ξ ^ 2 = (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) / (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  have hd : jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
    linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k ξ
  simp only [profDn, div_pow, hd]; ring

private lemma profSn_sq (k B ξ : ℝ) :
    profSn k B ξ ^ 2 = (1 - jacobiCn k ξ ^ 2) / (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  have hs : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ
  simp only [profSn, div_pow, hs]; ring

private lemma profSd_sq {k : ℝ} (hk : k ^ 2 < 1) (B ξ : ℝ) :
    profSd k B ξ ^ 2 =
      (1 - jacobiCn k ξ ^ 2) * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  have hs : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ
  have hd : jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
    linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k ξ
  simp only [profSd, div_pow, mul_pow, hs, hd]; ring

private lemma profSc_sq (k B ξ : ℝ) :
    profSc k B ξ ^ 2 =
      (1 - jacobiCn k ξ ^ 2) * jacobiCn k ξ ^ 2 / (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  have h1 := profSn_sq k B ξ; simp only [profSc, profSn, div_pow] at h1 ⊢
  calc (jacobiSn k ξ * jacobiCn k ξ) ^ 2 / (1 + B * jacobiCn k ξ ^ 2) ^ 2
      = (jacobiSn k ξ ^ 2 / (1 + B * jacobiCn k ξ ^ 2) ^ 2) * jacobiCn k ξ ^ 2 := by ring
    _ = _ := by rw [h1]; ring

private lemma profCd_sq {k : ℝ} (hk : k ^ 2 < 1) (B ξ : ℝ) :
    profCd k B ξ ^ 2 =
      jacobiCn k ξ ^ 2 * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 2 := by
  have h2 := profDn_sq hk B ξ; simp only [profCd, profDn, div_pow] at h2 ⊢
  calc (jacobiCn k ξ * jacobiDn k ξ) ^ 2 / (1 + B * jacobiCn k ξ ^ 2) ^ 2
      = jacobiCn k ξ ^ 2 * (jacobiDn k ξ ^ 2 / (1 + B * jacobiCn k ξ ^ 2) ^ 2) := by ring
    _ = _ := by rw [h2]; ring

private lemma profCn_eq (k B ξ : ℝ) :
    profCn k B ξ = jacobiCn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profCn, add_comm]

private lemma profDn_eq (k B ξ : ℝ) :
    profDn k B ξ = jacobiDn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profDn, add_comm]

private lemma profSn_eq (k B ξ : ℝ) :
    profSn k B ξ = jacobiSn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profSn, add_comm]

private lemma profSd_eq (k B ξ : ℝ) :
    profSd k B ξ = jacobiDn k ξ * jacobiSn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profSd, mul_comm (jacobiSn k ξ), add_comm]

private lemma profSc_eq (k B ξ : ℝ) :
    profSc k B ξ = jacobiCn k ξ * jacobiSn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profSc, mul_comm (jacobiSn k ξ), add_comm]

private lemma profCd_eq (k B ξ : ℝ) :
    profCd k B ξ = jacobiCn k ξ * jacobiDn k ξ / (B * jacobiCn k ξ ^ 2 + 1) := by
  simp only [profCd, add_comm]

private lemma scaled_differentiable {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (A β : ℝ) :
    Differentiable ℝ (fun x ↦ A * Φ (β * x)) :=
  (differentiable_const A).mul (hΦ.comp (differentiable_id.const_mul β))

private lemma scaled_differentiable_deriv {Φ : ℝ → ℝ} (hΦ0 : Differentiable ℝ Φ)
    (hΦ1 : Differentiable ℝ (deriv Φ)) (A β : ℝ) :
    Differentiable ℝ (deriv (fun x ↦ A * Φ (β * x))) := by
  have hd : deriv (fun x ↦ A * Φ (β * x)) = fun x ↦ A * β * deriv Φ (β * x) := by
    ext x
    have h1 : HasDerivAt (fun y ↦ β * y) (β * 1) x := (hasDerivAt_id x).const_mul β
    have h2 := ((hΦ0 (β * x)).hasDerivAt.comp x h1).const_mul A
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h2.deriv
  rw [hd]; exact (differentiable_const (A * β)).mul (hΦ1.comp (differentiable_id.const_mul β))

private lemma scaled_deriv2 {Φ : ℝ → ℝ} (hΦ0 : Differentiable ℝ Φ)
    (hΦ1 : Differentiable ℝ (deriv Φ)) (A β x : ℝ) :
    deriv (deriv (fun ξ ↦ A * Φ (β * ξ))) x = A * β ^ 2 * deriv (deriv Φ) (β * x) := by
  have hcomp : Differentiable ℝ (fun y ↦ Φ (β * y)) :=
    hΦ0.comp (differentiable_id.const_mul β)
  have hd_comp : deriv (fun y ↦ Φ (β * y)) = fun y ↦ β * deriv Φ (β * y) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ β * z) (β * 1) y := (hasDerivAt_id y).const_mul β
    simpa [Function.comp_def, mul_comm] using ((hΦ0 (β * y)).hasDerivAt.comp y h1).deriv
  have hd1 : deriv (fun ξ ↦ A * Φ (β * ξ)) = fun ξ ↦ A * deriv (fun y ↦ Φ (β * y)) ξ :=
    funext fun ξ ↦ deriv_const_mul A (hcomp ξ)
  have hd_comp_diff : Differentiable ℝ (deriv (fun y ↦ Φ (β * y))) := by
    rw [hd_comp]; exact (differentiable_const β).mul (hΦ1.comp (differentiable_id.const_mul β))
  rw [hd1, deriv_const_mul A (hd_comp_diff x), deriv2_comp_mul Φ hΦ0 hΦ1 β x]; ring

private lemma isCoupledNonlocalNLS_of_scaled_profiles
    {ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ ε₁ ε₂ A D β : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : u = fun x t : ℝ ↦
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * Φ₁ (β * x) : ℝ) : ℂ))
    (hv : v = fun x t : ℝ ↦
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * Φ₂ (β * x) : ℝ) : ℂ))
    (hΦ₁0 : Differentiable ℝ Φ₁) (hΦ₁1 : Differentiable ℝ (deriv Φ₁))
    (hΦ₂0 : Differentiable ℝ Φ₂) (hΦ₂1 : Differentiable ℝ (deriv Φ₂))
    (hΦ₁_par : ∀ ξ : ℝ, Φ₁ (-ξ) = ε₁ * Φ₁ ξ) (hΦ₂_par : ∀ ξ : ℝ, Φ₂ (-ξ) = ε₂ * Φ₂ ξ)
    (hode : ∀ x : ℝ,
      A * β ^ 2 * deriv (deriv Φ₁) (β * x) =
        ω₁ * (A * Φ₁ (β * x)) -
          (g₁₁ * ε₁ * (A * Φ₁ (β * x)) ^ 2 + g₁₂ * ε₂ * (D * Φ₂ (β * x)) ^ 2) *
            (A * Φ₁ (β * x)) ∧
      D * β ^ 2 * deriv (deriv Φ₂) (β * x) =
        ω₂ * (D * Φ₂ (β * x)) -
          (g₂₁ * ε₁ * (A * Φ₁ (β * x)) ^ 2 + g₂₂ * ε₂ * (D * Φ₂ (β * x)) ^ 2) *
            (D * Φ₂ (β * x))) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂ u v := by
  rw [hu, hv]
  refine @isCoupledNonlocalNLS_of_real_parity ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ ε₁ ε₂ _ _
    (scaled_differentiable hΦ₁0 A β) (scaled_differentiable_deriv hΦ₁0 hΦ₁1 A β)
    (scaled_differentiable hΦ₂0 D β) (scaled_differentiable_deriv hΦ₂0 hΦ₂1 D β)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [mul_neg, hΦ₁_par]; ring
  · simp only [mul_neg, hΦ₂_par]; ring
  · rw [scaled_deriv2 hΦ₁0 hΦ₁1 A β x, scaled_deriv2 hΦ₂0 hΦ₂1 D β x]; exact hode x

private lemma field_ode_reduce {num amp β den ω g₁ ε₁ amp₁ Q₁ g₂ ε₂ amp₂ Q₂ P : ℝ}
    (hden : den ≠ 0)
    (hpoly : amp * (β ^ 2 * P - (ω * den ^ 2 -
      (g₁ * ε₁ * amp₁ ^ 2 * Q₁ + g₂ * ε₂ * amp₂ ^ 2 * Q₂))) = 0) :
    amp * β ^ 2 * (num * P / den ^ 3) =
      ω * (amp * (num / den)) -
        (g₁ * ε₁ * (amp₁ ^ 2 * (Q₁ / den ^ 2)) + g₂ * ε₂ * (amp₂ ^ 2 * (Q₂ / den ^ 2))) *
          (amp * (num / den)) := by
  field_simp [hden]; linear_combination num * hpoly

private lemma cexp_mul_ofReal_eq {ω r₁ r₂ : ℝ} (hr : r₁ = r₂) (t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (r₁ : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (r₂ : ℂ) := by
  rw [hr]

private lemma jacobi_superposition_pair {ω₁ ω₂ r₁ r₁' r₂ r₂' k : ℝ} (hk : k ^ 2 < 1)
    (β Δ x t : ℝ)
    (h₁ : jacobiDn k Δ ≠ 0 →
      1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 → r₁ = r₁')
    (h₂ : jacobiDn k Δ ≠ 0 →
      1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 → r₂ = r₂') :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (r₁ : ℂ) =
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (r₁' : ℂ) ∧
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (r₂ : ℂ) =
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (r₂' : ℂ) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 :=
    (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  exact ⟨cexp_mul_ofReal_eq (h₁ hdn hden) t, cexp_mul_ofReal_eq (h₂ hdn hden) t⟩

/-! ### Private hyperbolic degeneration (`k → 1⁻`) helpers -/

private lemma tendsto_quot_cosh_sq {num : ℝ → ℝ} {L : ℝ}
    (hnum : Tendsto num (𝓝[<] 1) (𝓝 L)) {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ num k / (1 + B * jacobiCn k y ^ 2)) (𝓝[<] 1)
      (𝓝 (L * cosh y ^ 2 / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have hden0 : 1 + B * (1 / cosh y) ^ 2 ≠ 0 := by positivity
  have hden : Tendsto (fun k ↦ 1 + B * jacobiCn k y ^ 2) (𝓝[<] 1)
      (𝓝 (1 + B * (1 / cosh y) ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((tendsto_jacobiCn_nhdsLT_one y).pow 2))
  convert Tendsto.div hnum hden hden0 using 2; field_simp [hc, hD]; ring

private lemma tendsto_profDn_nhdsLT_one {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ profDn k B y) (𝓝[<] 1) (𝓝 (cosh y / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have h := tendsto_quot_cosh_sq (tendsto_jacobiDn_nhdsLT_one y) hB y
  have heq : 1 / cosh y * cosh y ^ 2 / (B + cosh y ^ 2) = cosh y / (B + cosh y ^ 2) := by
    field_simp [hc, hD]
  rwa [heq] at h

private lemma tendsto_profCd_nhdsLT_one {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ profCd k B y) (𝓝[<] 1) (𝓝 (1 / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have h := tendsto_quot_cosh_sq
    ((tendsto_jacobiCn_nhdsLT_one y).mul (tendsto_jacobiDn_nhdsLT_one y)) hB y
  have heq : 1 / cosh y * (1 / cosh y) * cosh y ^ 2 / (B + cosh y ^ 2) =
      1 / (B + cosh y ^ 2) := by field_simp [hc, hD]
  rwa [heq] at h

private lemma tendsto_profSd_nhdsLT_one {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ profSd k B y) (𝓝[<] 1) (𝓝 (sinh y / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have h := tendsto_quot_cosh_sq
    ((tendsto_jacobiSn_nhdsLT_one y).mul (tendsto_jacobiDn_nhdsLT_one y)) hB y
  rw [tanh_eq_sinh_div_cosh] at h
  have heq : sinh y / cosh y * (1 / cosh y) * cosh y ^ 2 / (B + cosh y ^ 2) =
      sinh y / (B + cosh y ^ 2) := by field_simp [hc, hD]
  rwa [heq] at h

private lemma tendsto_profSn_nhdsLT_one {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ profSn k B y) (𝓝[<] 1) (𝓝 (sinh y * cosh y / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have h := tendsto_quot_cosh_sq (tendsto_jacobiSn_nhdsLT_one y) hB y
  rw [tanh_eq_sinh_div_cosh] at h
  have heq : sinh y / cosh y * cosh y ^ 2 / (B + cosh y ^ 2) =
      sinh y * cosh y / (B + cosh y ^ 2) := by field_simp [hc, hD]
  rwa [heq] at h

private lemma tendsto_profSc_nhdsLT_one {B : ℝ} (hB : 0 < B) (y : ℝ) :
    Tendsto (fun k ↦ profSc k B y) (𝓝[<] 1) (𝓝 (sinh y / (B + cosh y ^ 2))) := by
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have hD : B + cosh y ^ 2 ≠ 0 := by have := sq_nonneg (cosh y); positivity
  have h := tendsto_quot_cosh_sq
    ((tendsto_jacobiSn_nhdsLT_one y).mul (tendsto_jacobiCn_nhdsLT_one y)) hB y
  rw [tanh_eq_sinh_div_cosh] at h
  have heq : sinh y / cosh y * (1 / cosh y) * cosh y ^ 2 / (B + cosh y ^ 2) =
      sinh y / (B + cosh y ^ 2) := by field_simp [hc, hD]
  rwa [heq] at h

private lemma tendsto_cexp_ofReal_profile {Φ : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {f : ℝ → ℂ} {lim : ℂ}
    (hlim : ∀ y : ℝ, Tendsto (fun k ↦ Φ k y) (𝓝[<] 1) (𝓝 (L y))) (ω A y t : ℝ)
    (hf : ∀ k, f k = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((A * Φ k y : ℝ) : ℂ))
    (hl : lim = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((A * L y : ℝ) : ℂ)) :
    Tendsto f (𝓝[<] 1) (𝓝 lim) := by
  have h : Tendsto
      (fun k ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((A * Φ k y : ℝ) : ℂ))
      (𝓝[<] 1) (𝓝 (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((A * L y : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hlim y)))
  rw [hl]; convert h using 1; ext k; exact hf k

/-! ### Solution XV (`(2.60)`–`(2.62a)`) and `k → 1⁻` limit to Hyperbolic Solution III -/

/-- **Solution XV** (Eqs. `(2.60)`–`(2.61)` with corrected coupling polynomials). -/
theorem solutionXV_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) (hmB : k ^ 2 - (1 - k ^ 2) * B ≠ 0)
    (hω₁ : (k ^ 2 - (1 - k ^ 2) * B) * ω₁ =
      (k ^ 2 * (2 - k ^ 2) + (1 - k ^ 2) * (4 + k ^ 2) * B) * β ^ 2)
    (hg₁₁ : (k ^ 2 - (1 - k ^ 2) * B) * (g₁₁ * A ^ 2) =
      2 * (k ^ 2 + 2 * (1 + k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : (k ^ 2 - (1 - k ^ 2) * B) * (g₁₂ * D ^ 2) =
      -6 * B * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : (k ^ 2 - (1 - k ^ 2) * B) * ω₂ = ((5 - k ^ 2) * k ^ 2 + (1 - k ^ 4) * B) * β ^ 2)
    (hg₂₁ : (k ^ 2 - (1 - k ^ 2) * B) * (g₂₁ * A ^ 2) =
      6 * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : (k ^ 2 - (1 - k ^ 2) * B) * (g₂₂ * D ^ 2) =
      -2 * B * (k ^ 2 - 2 * (2 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profDn k B) (Φ₂ := profCd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profDn]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profCd]; ring) t)
    (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (profDn_neg k B) (profCd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profDn k B)) (β * x) = _ from
        deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profDn_sq hk, profCd_sq hk, profDn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hmB ?_)
    linear_combination -A * ((B * c ^ 2 + 1) ^ 2 * hω₁ - (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profCd k B)) (β * x) = _ from
        deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profDn_sq hk, profCd_sq hk, profCd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hmB ?_)
    linear_combination -D * ((B * c ^ 2 + 1) ^ 2 * hω₂ - (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Superposition rewrite for **Solution XV** (Eqs. `(2.62)`–`(2.62a)`). -/
theorem solutionXV_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hsn : jacobiSn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ / 2 * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiDn_add_jacobiDn_sub hk (β * x) Δ]; field_simp [hdn, hden]
  · rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Hyperbolic limit `k → 1⁻` of **Solution XV** yielding **Hyperbolic Solution III** (`(1.10)`). -/
theorem solutionXV_tendsto_hyperbolicIII {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profDn_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profDn, mul_div_assoc]) (by simp only [mul_div_assoc]),
    tendsto_cexp_ofReal_profile (tendsto_profCd_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profCd, mul_div_assoc, mul_assoc]) (by simp only [mul_one_div])⟩

/-- Non-vacuity witness for **Solution XV** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXV_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -29 / 4, -17 / 4, -8, -24, 0, -16,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXV_isCoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XVI (`(2.40)`–`(2.42a)`) -/

/-- **Solution XVI** (Eqs. `(2.40)`–`(2.41)` with corrected coupling polynomials). -/
theorem solutionXVI_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = ((5 * k ^ 2 - 4) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = -2 * (k ^ 2 - (1 - k ^ 2) * B) *
      (3 * k ^ 2 - 2 * (1 - 3 * k ^ 2) * B - 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = 6 * (B + 1) * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : ω₂ = ((5 * k ^ 2 - 1) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = -6 * (k ^ 2 - (1 - k ^ 2) * B) *
      (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 = 2 * (B + 1) *
      (3 * k ^ 2 - 2 * (2 - 3 * k ^ 2) * B - 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profSc k B) (Φ₂ := profCd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSc]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profCd]; ring) t)
    (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (profSc_neg k B) (profCd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profSc k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSc_sq, profCd_sq hk, profSc_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) ?_
    linear_combination -A * ((B * c ^ 2 + 1) ^ 2 * hω₁ + (1 - c ^ 2) * c ^ 2 * hg₁₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profCd k B)) (β * x) = _ from
        deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSc_sq, profCd_sq hk, profCd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) ?_
    linear_combination -D * ((B * c ^ 2 + 1) ^ 2 * hω₂ + (1 - c ^ 2) * c ^ 2 * hg₂₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Superposition rewrite for **Solution XVI** (Eqs. `(2.42)`–`(2.42a)`, corrected sign). -/
theorem solutionXVI_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (hB : B = Real.jacobiShiftParam k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ) *
          (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiDn_sub_sub_jacobiDn_add hk (β * x) Δ]
    field_simp [hk0, hdn, hsn, hcn, hden]
  · rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Hyperbolic limit `k → 1⁻` of **Solution XVI** yielding **Hyperbolic Solution II** (`(1.7)`
with components `(u, v)` interchanged). -/
theorem solutionXVI_tendsto_hyperbolicII {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profSc_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profSc, mul_div_assoc]; ring_nf)
      (by simp only [mul_div_assoc, mul_assoc]),
    tendsto_cexp_ofReal_profile (tendsto_profCd_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profCd, mul_div_assoc, mul_assoc]) (by simp only [mul_one_div])⟩

/-- Non-vacuity witness for **Solution XVI** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXVI_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -29 / 4, -17 / 4, -2, -24, 0, -16,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXVI_isCoupledNonlocalNLS (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XVII (`(2.46)`–`(2.48a)`) and `k → 1⁻` limit to Hyperbolic Solution II -/

/-- **Solution XVII** (Eqs. `(2.46)`–`(2.47)` with corrected coupling polynomials). -/
theorem solutionXVII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) (hmB : k ^ 2 - (1 - k ^ 2) * B ≠ 0)
    (hω₁ : (k ^ 2 - (1 - k ^ 2) * B) * ω₁ = ((5 - k ^ 2) * k ^ 2 + (1 - k ^ 4) * B) * β ^ 2)
    (hg₁₁ : (k ^ 2 - (1 - k ^ 2) * B) * (g₁₁ * A ^ 2) =
      2 * (B + 1) * (3 * k ^ 2 + 2 * k ^ 2 * B + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : (k ^ 2 - (1 - k ^ 2) * B) * (g₁₂ * D ^ 2) =
      -6 * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : (k ^ 2 - (1 - k ^ 2) * B) * ω₂ =
      ((1 - k ^ 2) * (1 + 4 * k ^ 2) * B + k ^ 2 * (5 - 4 * k ^ 2)) * β ^ 2)
    (hg₂₁ : (k ^ 2 - (1 - k ^ 2) * B) * (g₂₁ * A ^ 2) =
      6 * (B + 1) * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : (k ^ 2 - (1 - k ^ 2) * B) * (g₂₂ * D ^ 2) =
      -2 * (3 * k ^ 2 + 4 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profCd k B) (Φ₂ := profSd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profCd]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSd]; ring) t)
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (profCd_neg k B) (profSd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profCd k B)) (β * x) = _ from
        deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profCd_sq hk, profSd_sq hk, profCd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hmB ?_)
    linear_combination -A * ((B * c ^ 2 + 1) ^ 2 * hω₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₁ +
      (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profSd k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profCd_sq hk, profSd_sq hk, profSd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hmB ?_)
    linear_combination -D * ((B * c ^ 2 + 1) ^ 2 * hω₂ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₁ +
      (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Superposition rewrite for **Solution XVII** (Eqs. `(2.48)`–`(2.48a)`). -/
theorem solutionXVII_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hsn : jacobiSn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ / (2 * jacobiSn k Δ) *
          (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hsn, hden]
  · rw [hB, Real.jacobiCn_sub_sub_jacobiCn_add hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Hyperbolic limit `k → 1⁻` of **Solution XVII** yielding **Hyperbolic Solution II** (`(1.7)`). -/
theorem solutionXVII_tendsto_hyperbolicII {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profCd_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profCd, mul_div_assoc, mul_assoc]) (by simp only [mul_one_div]),
    tendsto_cexp_ofReal_profile (tendsto_profSd_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profSd, mul_div_assoc, mul_assoc]) (by simp only [mul_div_assoc])⟩

/-- Non-vacuity witness for **Solution XVII** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXVII_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiCn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -17 / 4, -5, -16, 0, -24, 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXVII_isCoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XVIII (`(2.43)`–`(2.45a)`) -/

/-- **Solution XVIII** (Eqs. `(2.43)`–`(2.44)` with corrected coupling polynomials). -/
theorem solutionXVIII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hk0 : k ^ 2 ≠ 0) (hB : 0 < B)
    (hω₁ : (1 + B) * ω₁ = ((5 - k ^ 2) * B - (1 + k ^ 2)) * β ^ 2)
    (hg₁₁ : k ^ 2 * (1 + B) * (g₁₁ * A ^ 2) = 2 * (k ^ 2 - (1 - k ^ 2) * B) *
      (k ^ 2 - 2 * k ^ 2 * B + 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : k ^ 2 * (1 + B) * (g₁₂ * D ^ 2) =
      -6 * B * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : (1 + B) * ω₂ = ((5 - 4 * k ^ 2) * B - (4 * k ^ 2 + 1)) * β ^ 2)
    (hg₂₁ : k ^ 2 * (1 + B) * (g₂₁ * A ^ 2) =
      6 * (k ^ 2 - (1 - k ^ 2) * B) * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : k ^ 2 * (1 + B) * (g₂₂ * D ^ 2) =
      -2 * B * (k ^ 2 + 4 * k ^ 2 * B - 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have hkB1 : k ^ 2 * (1 + B) ≠ 0 := mul_ne_zero hk0 (by linarith)
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profSn k B) (Φ₂ := profSd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSn]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSd]; ring) t)
    (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (profSn_neg k B) (profSd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profSn k B)) (β * x) = _ from
        deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profSd_sq hk, profSn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hkB1 ?_)
    linear_combination -A * (k ^ 2 * (B * c ^ 2 + 1) ^ 2 * hω₁ + (1 - c ^ 2) * hg₁₁ +
      (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profSd k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profSd_sq hk, profSd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hkB1 ?_)
    linear_combination -D * (k ^ 2 * (B * c ^ 2 + 1) ^ 2 * hω₂ + (1 - c ^ 2) * hg₂₁ +
      (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Superposition rewrite for **Solution XVIII** (Eqs. `(2.45)`–`(2.45a)`). -/
theorem solutionXVIII_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ / (2 * jacobiSn k Δ) *
          (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiSn_add_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hcn, hden]
  · rw [hB, Real.jacobiCn_sub_sub_jacobiCn_add hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Hyperbolic limit `k → 1⁻` of **Solution XVIII** yielding **Hyperbolic Solution IV** (`(1.13)`
with components `(u, v)` interchanged). -/
theorem solutionXVIII_tendsto_hyperbolicIV {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * sinh (β * x) * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profSn_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profSn, mul_div_assoc]) (by simp only [mul_div_assoc, mul_assoc]),
    tendsto_cexp_ofReal_profile (tendsto_profSd_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profSd, mul_div_assoc, mul_assoc]) (by simp only [mul_div_assoc])⟩

/-- Non-vacuity witness for **Solution XVIII** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXVIII_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, 7 / 4, 1, -4, 0, -6, 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXVIII_isCoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XIX (`(2.57)`–`(2.59a)`) and `k → 1⁻` limit to Hyperbolic Solution IV -/

/-- **Solution XIX** (Eqs. `(2.57)`–`(2.58)`). -/
theorem solutionXIX_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : (1 + B) * ω₁ = ((5 - k ^ 2) * B - (1 + k ^ 2)) * β ^ 2)
    (hg₁₁ : (1 + B) * (g₁₁ * A ^ 2) =
      2 * (k ^ 2 - 2 * (2 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : (1 + B) * (g₁₂ * D ^ 2) =
      -6 * B * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : (1 + B) * ω₂ = ((2 - k ^ 2) * B - (4 + k ^ 2)) * β ^ 2)
    (hg₂₁ : (1 + B) * (g₂₁ * A ^ 2) =
      6 * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : (1 + B) * (g₂₂ * D ^ 2) =
      -2 * B * (k ^ 2 + 2 * (1 + k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have hB1 : 1 + B ≠ 0 := by linarith
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profSn k B) (Φ₂ := profSc k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSn]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSc]; ring) t)
    (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
    (profSn_neg k B) (profSc_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profSn k B)) (β * x) = _ from
        deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profSc_sq, profSn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hB1 ?_)
    linear_combination -A * ((B * c ^ 2 + 1) ^ 2 * hω₁ + (1 - c ^ 2) * hg₁₁ +
      (1 - c ^ 2) * c ^ 2 * hg₁₂)
  · rw [show deriv (deriv (profSc k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profSc_sq, profSc_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ hB1 ?_)
    linear_combination -D * ((B * c ^ 2 + 1) ^ 2 * hω₂ + (1 - c ^ 2) * hg₂₁ +
      (1 - c ^ 2) * c ^ 2 * hg₂₂)

/-- Superposition rewrite for **Solution XIX** (Eqs. `(2.59)`–`(2.59a)`). -/
theorem solutionXIX_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (hB : B = Real.jacobiShiftParam k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ) *
          (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiSn_add_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hcn, hden]
  · rw [hB, Real.jacobiDn_sub_sub_jacobiDn_add hk (β * x) Δ]
    field_simp [hk0, hdn, hsn, hcn, hden]

/-- Hyperbolic limit `k → 1⁻` of **Solution XIX** yielding **Hyperbolic Solution IV** (`(1.13)`). -/
theorem solutionXIX_tendsto_hyperbolicIV {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * sinh (β * x) * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profSn_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profSn, mul_div_assoc]) (by simp only [mul_div_assoc, mul_assoc]),
    tendsto_cexp_ofReal_profile (tendsto_profSc_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profSc, mul_div_assoc, mul_assoc]) (by simp only [mul_div_assoc])⟩

/-- Non-vacuity witness for **Solution XIX** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXIX_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiSn k (β * x) * jacobiCn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, 7 / 4, -5 / 4, -4, 0, -6, -2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXIX_isCoupledNonlocalNLS (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XX (`(2.50)`–`(2.53a)`) and `k → 1⁻` limit to Hyperbolic Solution I -/

/-- **Solution XX** (Eqs. `(2.50)`–`(2.51)`). -/
theorem solutionXX_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = -(1 + k ^ 2) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = 2 * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * B * (B + 1) * β ^ 2)
    (hω₂ : ω₂ = -(1 + k ^ 2) * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = 6 * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 = -2 * B * (B + 1) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profSn k B) (Φ₂ := profCd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSn]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profCd]; ring) t)
    (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
    (profSn_neg k B) (profCd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profSn k B)) (β * x) = _ from
        deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profCd_sq hk, profSn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) ?_
    linear_combination -A * ((B * c ^ 2 + 1) ^ 2 * hω₁ + (1 - c ^ 2) * hg₁₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profCd k B)) (β * x) = _ from
        deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x),
      mul_pow, mul_pow, profSn_sq, profCd_sq hk, profCd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) ?_
    linear_combination -D * ((B * c ^ 2 + 1) ^ 2 * hω₂ + (1 - c ^ 2) * hg₂₁ -
      c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Amplitude superposition rewrite for **Solution XX**. -/
theorem solutionXX_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiSn_add_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hcn, hden]
  · rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Coupling-normalized superposition rewrite for **Solution XX** (Eqs. `(2.53)`–`(2.53a)`). -/
theorem solutionXX_superposition_coupling {k B β A D ω₁ ω₂ g₁₁ g₂₂ Δ : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ^ 2 < 1) (hA : 0 < A) (hD : 0 < D) (hβ : 0 < β)
    (hsn : 0 < jacobiSn k Δ) (hcn : 0 < jacobiCn k Δ) (hg₁₁ : 0 < g₁₁) (hg₂₂ : g₂₂ < 0)
    (hB : B = Real.jacobiShiftParam k Δ)
    (hg₁₁A : g₁₁ * A ^ 2 = 2 * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₂D : g₂₂ * D ^ 2 = -2 * B * (B + 1) * β ^ 2) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((k * β / √(2 * g₁₁) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((k * β / √(2 * |g₂₂|) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  have hdn_pos : 0 < jacobiDn k Δ := jacobiDn_pos hk1 Δ
  have hdn : jacobiDn k Δ ≠ 0 := hdn_pos.ne'
  have hsn_ne : jacobiSn k Δ ≠ 0 := hsn.ne'
  have hcn_ne : jacobiCn k Δ ≠ 0 := hcn.ne'
  have hd_sq : jacobiDn k Δ ^ 2 = 1 - k ^ 2 * jacobiSn k Δ ^ 2 := jacobiDn_sq hk1.le Δ
  have hs_sq : jacobiSn k Δ ^ 2 + jacobiCn k Δ ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k Δ
  obtain ⟨hu, hv⟩ := solutionXX_superposition hk1 hB hsn_ne hcn_ne x t
  refine ⟨hu.trans (cexp_mul_ofReal_eq ?_ t), hv.trans (cexp_mul_ofReal_eq ?_ t)⟩
  · congr 1
    have hpos1 : 0 ≤ A * jacobiDn k Δ / (2 * jacobiCn k Δ) := by positivity
    have hpos2 : 0 ≤ k * β / √(2 * g₁₁) := by positivity
    refine (sq_eq_sq₀ hpos1 hpos2).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    have hg11_ne : g₁₁ ≠ 0 := hg₁₁.ne'
    rw [hB, Real.jacobiShiftParam_def] at hg₁₁A
    field_simp [hcn_ne, hg11_ne, hdn] at hg₁₁A ⊢
    linear_combination hg₁₁A + 2 * k ^ 2 * β ^ 2 * (hd_sq - hs_sq)
  · congr 1
    have hpos1 : 0 ≤ D * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) := by positivity
    have hpos2 : 0 ≤ k * β / √(2 * |g₂₂|) := by positivity
    refine (sq_eq_sq₀ hpos1 hpos2).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (abs_nonneg g₂₂)),
      abs_of_neg hg₂₂]
    have hg22_ne : g₂₂ ≠ 0 := hg₂₂.ne
    rw [hB, Real.jacobiShiftParam_def] at hg₂₂D
    field_simp [hsn_ne, hg22_ne, hdn] at hg₂₂D ⊢
    linear_combination hg₂₂D - 2 * k ^ 2 * β ^ 2 * jacobiSn k Δ ^ 2 * hd_sq

/-- Hyperbolic limit `k → 1⁻` of **Solution XX** yielding **Hyperbolic Solution I** (`(1.4)`). -/
theorem solutionXX_tendsto_hyperbolicI {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * sinh (β * x) * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))) :=
  ⟨tendsto_cexp_ofReal_profile (tendsto_profSn_nhdsLT_one hB) ω₁ A (β * x) t
      (fun k ↦ by simp only [profSn, mul_div_assoc]) (by simp only [mul_div_assoc, mul_assoc]),
    tendsto_cexp_ofReal_profile (tendsto_profCd_nhdsLT_one hB) ω₂ D (β * x) t
      (fun k ↦ by simp only [profCd, mul_div_assoc, mul_assoc]) (by simp only [mul_one_div])⟩

/-- Non-vacuity witness for **Solution XX** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXX_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiCn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -5 / 4, -5 / 4, -1, -12, -3, -4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXX_isCoupledNonlocalNLS (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Solution XXI (`(2.19)`–`(2.21a)`) -/

/-- **Solution XXI** (Eqs. `(2.19)`–`(2.20)` with corrected coupling polynomials). -/
theorem solutionXXI_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk1 : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = ((2 * k ^ 2 - 1) + 6 * k ^ 2 / B) * β ^ 2)
    (hg₁₁ : (1 - k ^ 2) * (g₁₁ * A ^ 2) = -2 * (k ^ 2 - (1 - k ^ 2) * B) *
      (3 * k ^ 2 / B - 4 * (1 - k ^ 2) - (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₂ : (1 - k ^ 2) * (g₁₂ * D ^ 2) = 6 * (k ^ 2 / B + (1 - k ^ 2) * B) * β ^ 2)
    (hω₂ : ω₂ = ((5 * k ^ 2 - 4) + 6 * k ^ 2 / B) * β ^ 2)
    (hg₂₁ : (1 - k ^ 2) * (g₂₁ * A ^ 2) = -6 * (k ^ 2 - (1 - k ^ 2) * B) *
      (k ^ 2 / B - 2 * (1 - k ^ 2) - (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₂ : (1 - k ^ 2) * (g₂₂ * D ^ 2) =
      2 * (3 * k ^ 2 / B - 2 * (1 - k ^ 2) + (1 - k ^ 2) * B) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have homB : (1 - k ^ 2) * B ≠ 0 := mul_ne_zero (by linarith) hB.ne'
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profCn k B) (Φ₂ := profDn k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profCn]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profDn]; ring) t)
    (differentiable_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_deriv_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (profCn_neg k B) (profDn_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profCn k B)) (β * x) = _ from
        deriv2_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB (β * x),
      mul_pow, mul_pow, profCn_sq, profDn_sq hk1, profCn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ homB ?_)
    have hω₁' : B * ω₁ = _ := congrArg (B * ·) hω₁
    have hg₁₁' : B * ((1 - k ^ 2) * (g₁₁ * A ^ 2)) = _ := congrArg (B * ·) hg₁₁
    have hg₁₂' : B * ((1 - k ^ 2) * (g₁₂ * D ^ 2)) = _ := congrArg (B * ·) hg₁₂
    field_simp [hB.ne'] at hω₁' hg₁₁' hg₁₂'
    linear_combination -A * ((1 - k ^ 2) * (B * c ^ 2 + 1) ^ 2 * hω₁' -
      c ^ 2 * hg₁₁' - (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂')
  · rw [show deriv (deriv (profDn k B)) (β * x) = _ from
        deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB (β * x),
      mul_pow, mul_pow, profCn_sq, profDn_sq hk1, profDn_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ homB ?_)
    have hω₂' : B * ω₂ = _ := congrArg (B * ·) hω₂
    have hg₂₁' : B * ((1 - k ^ 2) * (g₂₁ * A ^ 2)) = _ := congrArg (B * ·) hg₂₁
    have hg₂₂' : B * ((1 - k ^ 2) * (g₂₂ * D ^ 2)) = _ := congrArg (B * ·) hg₂₂
    field_simp [hB.ne'] at hω₂' hg₂₁' hg₂₂'
    linear_combination -D * ((1 - k ^ 2) * (B * c ^ 2 + 1) ^ 2 * hω₂' -
      c ^ 2 * hg₂₁' - (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂')

/-- Superposition rewrite for **Solution XXI** (Eqs. `(2.21)`–`(2.21a)`). -/
theorem solutionXXI_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) *
          (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ / 2 * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiCn_add_jacobiCn_sub hk (β * x) Δ]; field_simp [hdn, hcn, hden]
  · rw [hB, Real.jacobiDn_add_jacobiDn_sub hk (β * x) Δ]; field_simp [hdn, hden]

/-- Non-vacuity witness for **Solution XXI** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXXI_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, 1, -5 / 4, -4, 8, -8, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXXI_isCoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Obstruction showing **Solution XXI** Eq. `(2.20)` fails at `m = k² = 1` when `B > 0` and
`β ≠ 0`. -/
theorem solutionXXI_not_valid_at_one {k B β g₁₂ D : ℝ} (hk : k ^ 2 = 1) (hB : 0 < B)
    (hβ : β ≠ 0) :
    (1 - k ^ 2) * (g₁₂ * D ^ 2) ≠ 6 * (k ^ 2 / B + (1 - k ^ 2) * B) * β ^ 2 := by
  rw [hk, sub_self, zero_mul, zero_mul, add_zero]
  have hrhs : 0 < 6 * (1 / B) * β ^ 2 := by positivity
  exact hrhs.ne

/-! ### Solution XXII (`(2.25)`–`(2.27a)`) -/

/-- **Solution XXII** (Eqs. `(2.25)`–`(2.26)` with corrected coupling polynomials). -/
theorem solutionXXII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk1 : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : (B + 1) * ω₁ = ((2 - k ^ 2) * B - (4 + k ^ 2)) * β ^ 2)
    (hg₁₁ : (1 - k ^ 2) * (B + 1) * (g₁₁ * A ^ 2) = -2 * (k ^ 2 - (1 - k ^ 2) * B) *
      (3 * k ^ 2 - 2 * (1 - k ^ 2) * B + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : (1 - k ^ 2) * (B + 1) * (g₁₂ * D ^ 2) =
      6 * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hω₂ : (B + 1) * ω₂ = ((5 - 4 * k ^ 2) * B - (4 * k ^ 2 + 1)) * β ^ 2)
    (hg₂₁ : (1 - k ^ 2) * (B + 1) * (g₂₁ * A ^ 2) =
      -6 * (k ^ 2 - (1 - k ^ 2) * B) * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : (1 - k ^ 2) * (B + 1) * (g₂₂ * D ^ 2) =
      2 * (3 * k ^ 2 - 4 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have homB1 : (1 - k ^ 2) * (B + 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  refine isCoupledNonlocalNLS_of_scaled_profiles
    (ω₁ := ω₁) (ω₂ := ω₂) (A := A) (D := D) (β := β) (Φ₁ := profSc k B) (Φ₂ := profSd k B)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSc]; ring) t)
    (by ext x t; exact cexp_mul_ofReal_eq (by simp only [profSd]; ring) t)
    (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB)
    (profSc_neg k B) (profSd_neg k B) fun x ↦ ?_
  set c := jacobiCn k (β * x)
  refine ⟨?_, ?_⟩
  · rw [show deriv (deriv (profSc k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB (β * x),
      mul_pow, mul_pow, profSc_sq, profSd_sq hk1, profSc_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ homB1 ?_)
    linear_combination -A * ((1 - k ^ 2) * (B * c ^ 2 + 1) ^ 2 * hω₁ +
      (1 - c ^ 2) * c ^ 2 * hg₁₁ + (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₁₂)
  · rw [show deriv (deriv (profSd k B)) (β * x) = _ from
        deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB (β * x),
      mul_pow, mul_pow, profSc_sq, profSd_sq hk1, profSd_eq]
    refine field_ode_reduce (denom_ne_zero hB k (β * x)) (mul_left_cancel₀ homB1 ?_)
    linear_combination -D * ((1 - k ^ 2) * (B * c ^ 2 + 1) ^ 2 * hω₂ +
      (1 - c ^ 2) * c ^ 2 * hg₂₁ + (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) * hg₂₂)

/-- Superposition rewrite for **Solution XXII** (Eqs. `(2.27)`–`(2.27a)`, corrected sign). -/
theorem solutionXXII_superposition {k B β A D ω₁ ω₂ Δ : ℝ}
    (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (hB : B = Real.jacobiShiftParam k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ) *
          (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) : ℝ) : ℂ) ∧
    Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * jacobiDn k Δ / (2 * jacobiSn k Δ) *
          (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) : ℝ) : ℂ) := by
  refine jacobi_superposition_pair hk β Δ x t (fun hdn hden ↦ ?_) (fun hdn hden ↦ ?_)
  · rw [hB, Real.jacobiDn_sub_sub_jacobiDn_add hk (β * x) Δ]
    field_simp [hk0, hdn, hsn, hcn, hden]
  · rw [hB, Real.jacobiCn_sub_sub_jacobiCn_add hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Non-vacuity witness for **Solution XXII** at `k = 1/2, B = 1, β = 1, A = 1, D = 1`. -/
theorem solutionXXII_witness :
    ∃ k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * jacobiCn k (β * x) * jacobiSn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * jacobiSn k (β * x) * jacobiDn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -5 / 4, 1, 0, -8, 2, -4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionXXII_isCoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Obstruction showing **Solution XXII** Eq. `(2.26)` fails at `m = k² = 1` when `β ≠ 0`. -/
theorem solutionXXII_not_valid_at_one {k B β g₁₂ D : ℝ} (hk : k ^ 2 = 1) (hβ : β ≠ 0) :
    (1 - k ^ 2) * (B + 1) * (g₁₂ * D ^ 2) ≠
      6 * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2 := by
  simpa [hk] using hβ

private lemma quadratic_vanish_of_three {a b d t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃)
    (hp1 : a * t₁ ^ 2 + b * t₁ + d = 0)
    (hp2 : a * t₂ ^ 2 + b * t₂ + d = 0)
    (hp3 : a * t₃ ^ 2 + b * t₃ + d = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have h21 : a * (t₂ + t₁) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12.symm)
    linear_combination hp2 - hp1
  have h31 : a * (t₃ + t₁) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h13.symm)
    linear_combination hp3 - hp1
  have ha : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23.symm)
    linear_combination h31 - h21
  have hb : b = 0 := by linear_combination h21 - (t₂ + t₁) * ha
  have hd : d = 0 := by linear_combination hp1 - t₁ ^ 2 * ha - t₁ * hb
  exact ⟨ha, hb, hd⟩

private lemma cosh_lt_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    cosh a < cosh b := by
  have hexp_pos : 0 < exp b - exp a := sub_pos.mpr (exp_lt_exp.mpr hab)
  have hfac : 0 < 1 - exp (-(a + b)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hid : 2 * (cosh b - cosh a) = (exp b - exp a) * (1 - exp (-(a + b))) := by
    have ha' : exp (-a) = exp b * exp (-(a + b)) := by rw [← exp_add]; congr 1; ring
    have hb' : exp (-b) = exp a * exp (-(a + b)) := by rw [← exp_add]; congr 1; ring
    rw [cosh_eq, cosh_eq]
    linarith [ha', hb']
  nlinarith

private lemma standing_wave_ode_of_isCoupledNonlocalNLS
    {g₁₁ g₁₂ g₂₁ g₂₂ ω₁ ω₂ A D : ℝ} (ε : ℝ) {f : ℝ → ℝ}
    (hf0 : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hodd : ∀ x : ℝ, f (-x) = ε * f x) (hAD : A ≠ 0 ∨ D ≠ 0)
    (hnls : IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * f x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * f x : ℝ) : ℂ))) :
    ∃ ω G : ℝ, ∀ x : ℝ, deriv (deriv f) x - ω * f x + G * f x ^ 3 = 0 := by
  have hdt : ∀ (ω c : ℝ),
      deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (c : ℂ)) 0 =
        Complex.I * (ω : ℂ) * (c : ℂ) := fun ω c ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ω : ℂ) * (τ : ℂ))
        (Complex.I * (ω : ℂ) * 1) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (ω : ℂ))
    simpa [mul_assoc] using (h1.cexp.mul_const (c : ℂ)).deriv
  have hdxx : ∀ (c : ℝ) (x : ℝ),
      deriv (deriv (fun ξ : ℝ ↦ ((c * f ξ : ℝ) : ℂ))) x =
        ((c * deriv (deriv f) x : ℝ) : ℂ) := fun c x ↦ by
    have hf' : deriv (fun ξ : ℝ ↦ ((c * f ξ : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ ((c * deriv f ξ : ℝ) : ℂ) := by
      ext ξ
      have h1 : HasDerivAt (fun z : ℝ ↦ c * f z) (c * deriv f ξ) ξ :=
        (hf0 ξ).hasDerivAt.const_mul c
      simpa using h1.ofReal_comp.deriv
    rw [hf']
    have h2 : HasDerivAt (fun z : ℝ ↦ c * deriv f z) (c * deriv (deriv f) x) x :=
      (hf1 x).hasDerivAt.const_mul c
    simpa using h2.ofReal_comp.deriv
  rcases hAD with hA | hD
  · refine ⟨ω₁, ε * (g₁₁ * A ^ 2 + g₁₂ * D ^ 2), fun x ↦ ?_⟩
    have h1 := (hnls.pde x 0).1
    have ht1 : deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (τ : ℂ)) *
        ((A * f x : ℝ) : ℂ)) 0 = Complex.I * (ω₁ : ℂ) * ((A * f x : ℝ) : ℂ) :=
      hdt ω₁ (A * f x)
    have hx0 : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * ((0 : ℝ) : ℂ)) *
        ((A * f ξ : ℝ) : ℂ)) = fun ξ : ℝ ↦ ((A * f ξ : ℝ) : ℂ) := by
      ext ξ; simp
    rw [ht1, hx0, hdxx A x] at h1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      hodd x, Complex.star_def, Complex.conj_ofReal] at h1
    have hI : Complex.I * (Complex.I * (ω₁ : ℂ) * ((A * f x : ℝ) : ℂ)) =
        ((-(ω₁ * (A * f x)) : ℝ) : ℂ) := by
      push_cast; linear_combination (ω₁ : ℂ) * (A : ℂ) * (f x : ℂ) * Complex.I_sq
    rw [hI] at h1
    norm_cast at h1
    apply mul_left_cancel₀ hA
    linear_combination h1
  · refine ⟨ω₂, ε * (g₂₁ * A ^ 2 + g₂₂ * D ^ 2), fun x ↦ ?_⟩
    have h2 := (hnls.pde x 0).2
    have ht2 : deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (τ : ℂ)) *
        ((D * f x : ℝ) : ℂ)) 0 = Complex.I * (ω₂ : ℂ) * ((D * f x : ℝ) : ℂ) :=
      hdt ω₂ (D * f x)
    have hx0 : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * ((0 : ℝ) : ℂ)) *
        ((D * f ξ : ℝ) : ℂ)) = fun ξ : ℝ ↦ ((D * f ξ : ℝ) : ℂ) := by
      ext ξ; simp
    rw [ht2, hx0, hdxx D x] at h2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      hodd x, Complex.star_def, Complex.conj_ofReal] at h2
    have hI : Complex.I * (Complex.I * (ω₂ : ℂ) * ((D * f x : ℝ) : ℂ)) =
        ((-(ω₂ * (D * f x)) : ℝ) : ℂ) := by
      push_cast; linear_combination (ω₂ : ℂ) * (D : ℂ) * (f x : ℂ) * Complex.I_sq
    rw [hI] at h2
    norm_cast at h2
    apply mul_left_cancel₀ hD
    linear_combination h2

/-- PDE ansatz obstruction at `m = 1` for **Solution XXI**: for any `B > 0`, `β ≠ 0`, and
`(A, D) ≠ (0, 0)`, the `m = 1` hyperbolic limit profile `cosh(β x) / (B + cosh(β x)²)` cannot
solve `IsCoupledNonlocalNLS` for any coupling constants `(g₁₁, g₁₂, g₂₁, g₂₂)` or frequencies
`(ω₁, ω₂)`. -/
theorem solutionXXI_hyperbolic_ansatz_not_nls {B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hB : 0 < B) (hβ : β ≠ 0) (hAD : A ≠ 0 ∨ D ≠ 0) :
    ¬ IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * cosh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ)) := by
  intro hnls
  have hnls' : IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypCoshProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshProfile B β x : ℝ) : ℂ)) := by
    convert hnls using 3 <;> simp [hypCoshProfile_apply, mul_div_assoc]
  obtain ⟨ω, G, hode⟩ := standing_wave_ode_of_isCoupledNonlocalNLS (1 : ℝ)
    (differentiable_hypCoshProfile hB β) (differentiable_deriv_hypCoshProfile hB β)
    (fun x ↦ by rw [hypCoshProfile_neg, one_mul]) hAD hnls'
  have hpoly : ∀ y : ℝ,
      (β ^ 2 - ω) * (cosh y ^ 2) ^ 2 +
        (G - 2 * B * ω - (6 * B + 2) * β ^ 2) * (cosh y ^ 2) +
        ((B ^ 2 + 6 * B) * β ^ 2 - B ^ 2 * ω) = 0 := fun y ↦ by
    have hxy := hode (y / β)
    have hby : β * (y / β) = y := mul_div_cancel₀ y hβ
    rw [deriv_deriv_hypCoshProfile hB β (y / β), hypCoshProfile_apply, hby] at hxy
    have hden : B + cosh y ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB y
    have hch : cosh y ≠ 0 := (cosh_pos y).ne'
    field_simp [hden] at hxy
    apply mul_left_cancel₀ hch
    linear_combination hxy
  have hc01 : cosh 0 < cosh 1 := cosh_lt_cosh_of_nonneg (by norm_num) (by norm_num)
  have hc12 : cosh 1 < cosh 2 := cosh_lt_cosh_of_nonneg (by norm_num) (by norm_num)
  have hc02 : cosh 0 < cosh 2 := hc01.trans hc12
  have hs12 : cosh 0 ^ 2 ≠ cosh 1 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 0, cosh_pos 1]) hc01).ne
  have hs23 : cosh 1 ^ 2 ≠ cosh 2 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 1, cosh_pos 2]) hc12).ne
  have hs13 : cosh 0 ^ 2 ≠ cosh 2 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 0, cosh_pos 2]) hc02).ne
  obtain ⟨ha, _, hd⟩ := quadratic_vanish_of_three hs12 hs23 hs13 (hpoly 0) (hpoly 1) (hpoly 2)
  have hzero : 6 * B * β ^ 2 = 0 := by linear_combination hd - B ^ 2 * ha
  have hpos : 0 < 6 * B * β ^ 2 := mul_pos (mul_pos (by norm_num) hB) (sq_pos_iff.mpr hβ)
  exact hpos.ne' hzero

/-- PDE ansatz obstruction at `m = 1` for **Solution XXII**: for any `B > 0`, `β ≠ 0`, and
`(A, D) ≠ (0, 0)`, the `m = 1` hyperbolic limit profile `sinh(β x) / (B + cosh(β x)²)` cannot
solve `IsCoupledNonlocalNLS` for any coupling constants `(g₁₁, g₁₂, g₂₁, g₂₂)` or frequencies
`(ω₁, ω₂)`. -/
theorem solutionXXII_hyperbolic_ansatz_not_nls {B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hB : 0 < B) (hβ : β ≠ 0) (hAD : A ≠ 0 ∨ D ≠ 0) :
    ¬ IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * sinh (β * x) / (B + cosh (β * x) ^ 2) : ℝ) : ℂ)) := by
  intro hnls
  have hnls' : IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypSinhProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypSinhProfile B β x : ℝ) : ℂ)) := by
    convert hnls using 3 <;> simp [hypSinhProfile_apply, mul_div_assoc]
  obtain ⟨ω, G, hode⟩ := standing_wave_ode_of_isCoupledNonlocalNLS (-1 : ℝ)
    (differentiable_hypSinhProfile hB β) (differentiable_deriv_hypSinhProfile hB β)
    (fun x ↦ by rw [hypSinhProfile_neg]; ring) hAD hnls'
  have hpoly : ∀ y : ℝ, 0 < y →
      (β ^ 2 - ω) * (cosh y ^ 2) ^ 2 +
        (G - 2 * B * ω - (6 * B + 6) * β ^ 2) * (cosh y ^ 2) +
        ((B ^ 2 + 2 * B) * β ^ 2 - B ^ 2 * ω - G) = 0 := fun y hy ↦ by
    have hxy := hode (y / β)
    have hby : β * (y / β) = y := mul_div_cancel₀ y hβ
    rw [deriv_deriv_hypSinhProfile hB β (y / β), hypSinhProfile_apply, hby] at hxy
    have hden : B + cosh y ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB y
    have hsh : sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
    have hsh2 : sinh y ^ 2 = cosh y ^ 2 - 1 := by linarith [cosh_sq_sub_sinh_sq y]
    field_simp [hden] at hxy
    rw [hsh2] at hxy
    apply mul_left_cancel₀ hsh
    linear_combination hxy
  have hc12 : cosh 1 < cosh 2 := cosh_lt_cosh_of_nonneg (by norm_num) (by norm_num)
  have hc23 : cosh 2 < cosh 3 := cosh_lt_cosh_of_nonneg (by norm_num) (by norm_num)
  have hc13 : cosh 1 < cosh 3 := hc12.trans hc23
  have hs12 : cosh 1 ^ 2 ≠ cosh 2 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 1, cosh_pos 2]) hc12).ne
  have hs23 : cosh 2 ^ 2 ≠ cosh 3 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 2, cosh_pos 3]) hc23).ne
  have hs13 : cosh 1 ^ 2 ≠ cosh 3 ^ 2 :=
    (sq_lt_sq' (by linarith [cosh_pos 1, cosh_pos 3]) hc13).ne
  obtain ⟨ha, hb, hd⟩ := quadratic_vanish_of_three hs12 hs23 hs13
    (hpoly 1 (by norm_num)) (hpoly 2 (by norm_num)) (hpoly 3 (by norm_num))
  have hzero : -6 * (B + 1) * β ^ 2 = 0 := by
    linear_combination hb + hd - (B ^ 2 + 2 * B) * ha
  have hneg : -6 * (B + 1) * β ^ 2 < 0 := by
    have hpos : 0 < 6 * (B + 1) * β ^ 2 := by positivity
    linarith
  exact hneg.ne hzero

end Papers.arxiv_2209_06976
