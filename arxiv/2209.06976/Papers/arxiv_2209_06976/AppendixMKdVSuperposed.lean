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
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt

import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.HyperbolicCalculus
import Papers.arxiv_2209_06976.AppendixMKdVPeriodic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superposed Periodic and Hyperbolic Nonlocal mKdV Solutions (Appendix B, Solutions XVII–XXI)

This module formalizes Solutions XVII–XXI (Eqs. `(4.39)`–`(4.53)`) of Appendix B of Khare–Saxena
(`arXiv:2209.06976v1`) for `IsUncoupledNonlocalMKdV` under standard Lean axioms, building on the
traveling-wave reductions in `AppendixMKdVPeriodic`.

## Main declarations

* `Papers.arxiv_2209_06976.appendixBSolutionXVII_isUncoupledNonlocalMKdV` through
  `Papers.arxiv_2209_06976.appendixBSolutionXXI_isUncoupledNonlocalMKdV`:
  superposed periodic and hyperbolic kink/pulse solutions XVII–XXI (`(4.39)`–`(4.53)`), with
  real and complex-shift superposition identities and non-vacuity parameter witnesses.

## Source correspondence

* `main.tex` (v1), Appendix B (with `m = k²`):
  - Eqs. `(4.39)`–`(4.53)`: Solutions XVII–XXI.

## Formalization Notes

* Eq. `(4.41)` prints `√(2 m / |g|)` instead of `√(m / |g|)`; Eq. `(4.50)` omits
  `1 / √g` and writes `β x` instead of `ξ = β (x - c t)`; Eq. `(4.52)` prints
  `β² = 4(B + 1)/(B + 2)²` instead of `β² = 4 B (B + 1) |g| / (2 B + 1)²` (at `g = -1`).
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real

private lemma jacobiSn_sq_eq' (k ξ : ℝ) : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiDn_sq_eq' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_eq' k ξ

/-! ### Solutions XVII–XXI (`(4.39)`–`(4.53)`): Superposed Periodic and Hyperbolic Solutions -/

private lemma hasDerivAt_jacobiCn_sq' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x ^ 2) (-2 * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ :=
  by convert (hasDerivAt_jacobiCn hk ξ).pow 2 using 1; ring

private lemma hasDerivAt_poly_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) (a₄ a₂ a₀ ξ : ℝ) :
    HasDerivAt (fun x ↦ a₄ * jacobiCn k x ^ 4 + a₂ * jacobiCn k x ^ 2 + a₀)
      (-2 * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * (2 * a₄ * jacobiCn k ξ ^ 2 + a₂)) ξ := by
  have h4 : HasDerivAt (fun x ↦ jacobiCn k x ^ 4)
      (-4 * jacobiSn k ξ * jacobiCn k ξ ^ 3 * jacobiDn k ξ) ξ := by
    convert (hasDerivAt_jacobiCn hk ξ).pow 4 using 1; ring
  convert ((h4.const_mul a₄).add ((hasDerivAt_jacobiCn_sq' hk ξ).const_mul a₂)).add_const a₀
    using 1; ring

private lemma deriv_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    {P P' : ℝ → ℝ} (hP : ∀ ξ : ℝ, HasDerivAt P (P' ξ) ξ) (ξ : ℝ) :
    deriv (fun y ↦ P y / (1 + B * jacobiCn k y ^ 2)) ξ =
      (P' ξ * (1 + B * jacobiCn k ξ ^ 2) +
        2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * P ξ) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2 := by
  have hden : 1 + B * jacobiCn k ξ ^ 2 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  have hd_den : HasDerivAt (fun y ↦ 1 + B * jacobiCn k y ^ 2)
      (-2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ := by
    convert ((hasDerivAt_jacobiCn_sq' hk ξ).const_mul B).const_add 1 using 1; ring
  convert ((hP ξ).div hd_den hden).deriv using 1; field_simp [hden]; ring

private lemma isUncoupledNonlocalMKdV_of_jacobiCn_quotient
    {k B g A β c ε : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    {P P' N N' : ℝ → ℝ}
    (hG0 : Differentiable ℝ (fun ξ ↦ P ξ / (1 + B * jacobiCn k ξ ^ 2)))
    (hG1_diff : Differentiable ℝ (deriv (fun ξ ↦ P ξ / (1 + B * jacobiCn k ξ ^ 2))))
    (hP : ∀ ξ : ℝ, HasDerivAt P (P' ξ) ξ)
    (hP_par : ∀ ξ : ℝ, P (-ξ) = ε * P ξ)
    (hG2 : deriv (deriv (fun ξ ↦ P ξ / (1 + B * jacobiCn k ξ ^ 2))) =
      fun ξ ↦ N ξ / (B * jacobiCn k ξ ^ 2 + 1) ^ 3)
    (hN : ∀ ξ : ℝ, HasDerivAt N (N' ξ) ξ)
    (hode : ∀ ξ : ℝ,
      let G₁ := P' ξ * (1 + B * jacobiCn k ξ ^ 2) +
        2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * P ξ;
      -c * (A * G₁ * (B * jacobiCn k ξ ^ 2 + 1) ^ 2) +
        β ^ 2 * (A * (N' ξ * (B * jacobiCn k ξ ^ 2 + 1) +
          6 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * N ξ)) +
        6 * g * ε * (A * (P ξ / (1 + B * jacobiCn k ξ ^ 2))) ^ 2 *
          (A * G₁ * (B * jacobiCn k ξ ^ 2 + 1) ^ 2) = 0) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * P (β * (x - c * t)) / (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  rw [show (fun x t ↦ A * P (β * (x - c * t)) / (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) =
    fun x t ↦ A * (P (β * (x - c * t)) / (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) by
    ext x t; ring]
  have hden_diff : Differentiable ℝ (fun ξ ↦ (B * jacobiCn k ξ ^ 2 + 1) ^ 3) :=
    (((differentiable_jacobiCn hk).pow 2).const_mul B |>.add_const 1).pow 3
  have hden_ne : ∀ ξ : ℝ, (B * jacobiCn k ξ ^ 2 + 1) ^ 3 ≠ 0 := fun ξ ↦ by
    have := sq_nonneg (jacobiCn k ξ); positivity
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := ε) hG0 hG1_diff
    (by rw [hG2]; exact Differentiable.div (fun ξ ↦ (hN ξ).differentiableAt) hden_diff hden_ne)
    (fun ξ ↦ by simp [hP_par, jacobiCn_neg, mul_div_assoc]) fun ξ ↦ ?_
  have hbase : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  have hden1 : HasDerivAt (fun x ↦ B * jacobiCn k x ^ 2 + 1)
      (-2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ := by
    convert ((hasDerivAt_jacobiCn_sq' hk ξ).const_mul B).add_const 1 using 1; ring
  have hd3 : deriv (deriv (deriv (fun y ↦ P y / (1 + B * jacobiCn k y ^ 2)))) ξ =
      (N' ξ * (B * jacobiCn k ξ ^ 2 + 1) +
        6 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * N ξ) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 4 := by
    rw [hG2]; convert ((hN ξ).div (hden1.pow 3) (hden_ne ξ)).deriv using 1
    simp only [Pi.pow_apply]; field_simp [hbase]; ring
  have hode' := hode ξ; dsimp only at hode'
  rw [deriv_div_one_add_mul_jacobiCn_sq hk hB hP ξ, hd3]
  rw [show 1 + B * jacobiCn k ξ ^ 2 = B * jacobiCn k ξ ^ 2 + 1 by ring] at hode' ⊢
  field_simp [hbase] at hode' ⊢; linear_combination hode'

/-- **Appendix B, Solution XVII** (Eqs. `(4.39)`–`(4.40)`):
`u(x,t) = A dn(ξ, k) cn(ξ, k) / (1 + B cn(ξ, k)²)` (`ξ = β(x - c t)`) solves
`IsUncoupledNonlocalMKdV g u` when `0 < k < 1`, `g < 0`, `B = k / (1 - k)`,
`c = -(1 + k² + 6 k) β²`, and `|g| A² = 4 k β² / (1 - k)²`. -/
theorem appendixBSolutionXVII_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hc : c = -(1 + k ^ 2 + 6 * k) * β ^ 2)
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2 / (1 - k) ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have h1k : 1 - k ≠ 0 := by linarith
  have hB_pos : 0 < B := by rw [hB]; exact div_pos hk0 (by linarith)
  rw [abs_of_neg hg] at hgA
  rw [show (fun x t ↦ A * jacobiDn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
      (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) =
    fun x t ↦ A * (jacobiCn k (β * (x - c * t)) * jacobiDn k (β * (x - c * t))) /
      (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) by ext x t; ring]
  set a₄ := B ^ 2 * k ^ 2 - B ^ 2 + 2 * B * k ^ 2
  set a₂ := -2 * B ^ 2 * k ^ 2 + 2 * B ^ 2 - 10 * B * k ^ 2 + 6 * B - 6 * k ^ 2
  set a₀ := 6 * B * k ^ 2 - 6 * B + 5 * k ^ 2 - 1
  refine isUncoupledNonlocalMKdV_of_jacobiCn_quotient hk hB_pos (ε := 1)
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB_pos)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB_pos)
    (fun y ↦ (hasDerivAt_jacobiCn hk y).mul (hasDerivAt_jacobiDn hk y))
    (fun ξ ↦ by simp [jacobiCn_neg, jacobiDn_neg])
    (by ext ξ; rw [deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB_pos ξ])
    (fun ξ ↦ by
      convert ((hasDerivAt_jacobiCn hk ξ).mul (hasDerivAt_jacobiDn hk ξ)).mul
        (hasDerivAt_poly_jacobiCn_sq hk a₄ a₂ a₀ ξ) using 1
      funext y; simp only [Pi.mul_apply]; ring)
    fun ξ ↦ ?_
  dsimp only [a₄, a₂, a₀]
  have hden : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  rw [show 1 + B * jacobiCn k ξ ^ 2 = B * jacobiCn k ξ ^ 2 + 1 by ring]
  field_simp [hden, h1k]; rw [hc, hB] at *; field_simp [h1k] at hgA ⊢
  simp only [Pi.mul_apply]
  ring_nf; rw [show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, jacobiDn_sq_eq' hk ξ]
  set C := jacobiCn k ξ ^ 2
  linear_combination
    -6 * A * jacobiSn k ξ * C * (k - 1) ^ 2 * (C * k - k - 1) * (C * k ^ 2 - k ^ 2 + 1) * hgA

private lemma eq_sqrt_div_mul_of_sq_eq {g A β r : ℝ} (hg : g < 0) (hr : 0 ≤ r)
    (hsq : |g| * A ^ 2 = r * β ^ 2) (hsign : 0 ≤ A * β) :
    A = √(r / |g|) * β := by
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  by_cases hβ : β = 0
  · subst hβ; simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hA0 : A = 0 := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact absurd h hg_pos.ne'
      · exact sq_eq_zero_iff.mp h
    simp [hA0]
  · have hA2 : A ^ 2 = (√(r / |g|) * β) ^ 2 := by
      rw [mul_pow, sq_sqrt (div_nonneg hr hg_pos.le)]
      field_simp [hg_pos.ne']
      linarith
    have hprod : (A - √(r / |g|) * β) * (A + √(r / |g|) * β) = 0 := by
      linear_combination hA2
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · have hneg : A = -(√(r / |g|) * β) := by linarith
      by_cases hsq0 : √(r / |g|) = 0
      · simp [hneg, hsq0]
      · have hsq_pos : 0 < √(r / |g|) := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hsq0)
        have hbad : A * β < 0 := by rw [hneg]; nlinarith [sq_pos_iff.mpr hβ]
        linarith

/-- Rationalized real-shift kink-antikink superposition identity for **Appendix B, Solution XVII**
(for `B = Real.jacobiShiftParam k Δ`; for the complex-shift identity at `B = k / (1 - k)`, see
`appendixBSolutionXVII_complexShift_superposition`):
`A dn(ξ, k) cn(ξ, k) / (1 + B cn(ξ, k)²) =`
`(A dn(Δ, k)² / (2 sn(Δ, k))) (sn(ξ + Δ, k) - sn(ξ - Δ, k))`. -/
theorem appendixBSolutionXVII_superposition {k A B β c Δ x t : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hsn : jacobiSn k Δ ≠ 0) :
    A * jacobiDn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) =
      (A * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ)) *
        (jacobiSn k (β * (x - c * t) + Δ) - jacobiSn k (β * (x - c * t) - Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * (x - c * t)) ^ 2 ≠ 0 :=
    (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * (x - c * t)) Δ).ne'
  rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * (x - c * t)) Δ]; field_simp [hdn, hsn, hden]

/-- Pointwise complex-shift kink–antikink superposition identity for **Appendix B, Solution XVII**
(repaired Eq. `(4.41)` at `B = k / (1 - k)` and `|g| A² = 4 k β² / (1 - k)²`): for
`Δ = K(k) + i K'(k) / 2` (satisfying `sn(Δ, k) = 1 / √k`, `complexSn_quarterHalfShift`),
`u(x, t) = √(m / |g|) β [sn(ξ + Δ, m) - sn(ξ - Δ, m)]` for all `x, t : ℝ`. -/
theorem appendixBSolutionXVII_complexShift_superposition {k g A B β c : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2 / (1 - k) ^ 2) (hsign : 0 ≤ A * β) (x t : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    let ξ : ℝ := β * (x - c * t)
    ((A * jacobiDn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2) : ℝ) : ℂ) =
      ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
        (JacobiElliptic.complexSn k ((ξ : ℂ) + Δ) -
          JacobiElliptic.complexSn k ((ξ : ℂ) - Δ)) := by
  intro Δ ξ
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  have hA : A = √(4 * k / (1 - k) ^ 2 / |g|) * β := by
    refine eq_sqrt_div_mul_of_sq_eq hg (by positivity) ?_ hsign
    rw [hgA]; ring
  have hcoeff : √(4 * k / (1 - k) ^ 2 / |g|) = √(k ^ 2 / |g|) * (2 / (√k * (1 - k))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      sq_sqrt hk0.le]
    field_simp [hk0.ne', h1k.ne', hg_pos.ne']
    ring
  rw [complexSn_add_sub_sub_quarterHalfShift hk0 hk1 ξ]
  exact_mod_cast (by rw [hB, hA, hcoeff]; ring :
    A * jacobiDn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2) =
      (√(k ^ 2 / |g|) * β) *
        (2 / (√k * (1 - k)) * (jacobiDn k ξ * jacobiCn k ξ /
          (1 + k / (1 - k) * jacobiCn k ξ ^ 2))))

/-- Algebraic complex-shift verification for **Appendix B, Solution XVII** (Eq. `(4.41)`):
for a complex shift `Δ` satisfying `sn²(Δ, k) = 1 / k` and `dn²(Δ, k) = 1 - k`, the elliptic
shift ratio equals `k / (1 - k)` and the squared superposition prefactor equals
`k² β² / |g| = m β² / |g|` (showing that Eq. `(4.41)`'s printed `√(2 m / |g|)` exceeds the
exact amplitude `√(m / |g|)` by a factor of `√2`). -/
theorem appendixBSolutionXVII_complexShift_coeff {k g A β : ℝ} {snΔ dnΔ : ℂ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0)
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2 / (1 - k) ^ 2)
    (hsn : snΔ ^ 2 = (k : ℂ)⁻¹) (hdn : dnΔ ^ 2 = (1 - k : ℂ)) :
    ((k : ℂ) ^ 2 * snΔ ^ 2 / dnΔ ^ 2 = ((k / (1 - k) : ℝ) : ℂ)) ∧
      (((A : ℂ) * dnΔ ^ 2 / (2 * snΔ)) ^ 2 = ((k ^ 2 * β ^ 2 / |g| : ℝ) : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have h1k_ne : (1 - (k : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hg_ne : ((|g| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hg.ne).ne'
  have hgA_c : ((|g| : ℝ) : ℂ) * (A : ℂ) ^ 2 = 4 * (k : ℂ) * (β : ℂ) ^ 2 / (1 - (k : ℂ)) ^ 2 := by
    exact_mod_cast hgA
  refine ⟨by rw [hsn, hdn]; push_cast; field_simp [hk_ne, h1k_ne], ?_⟩
  calc ((A : ℂ) * dnΔ ^ 2 / (2 * snΔ)) ^ 2
      = (A : ℂ) ^ 2 * (1 - (k : ℂ)) ^ 2 / (4 * (k : ℂ)⁻¹) := by
        rw [div_pow, mul_pow, mul_pow, hsn, hdn]; norm_num
    _ = ((|g| : ℝ) : ℂ) * (A : ℂ) ^ 2 * (1 - (k : ℂ)) ^ 2 * (k : ℂ) / (4 * ((|g| : ℝ) : ℂ)) := by
        field_simp [hk_ne, hg_ne]
    _ = ((k ^ 2 * β ^ 2 / |g| : ℝ) : ℂ) := by
        rw [hgA_c]; push_cast; field_simp [h1k_ne, hg_ne]

/-- Non-vacuity witness for **Appendix B, Solution XVII** at
`k = 1/4, B = 1/3, g = -1, β = 1, A = 4/3, c = -41/16`. -/
theorem appendixBSolutionXVII_exists :
    ∃ k g A B β c : ℝ, 0 < k ∧ k < 1 ∧ g < 0 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
          (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) :=
  ⟨1 / 4, -1, 4 / 3, 1 / 3, 1, -41 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, appendixBSolutionXVII_isUncoupledNonlocalMKdV (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Appendix B, Superposed Solution XVIII** (Eqs. `(4.42)`–`(4.43)`):
`u(x,t) = A sn(ξ, k) / (1 + B cn(ξ, k)²)` (`ξ = β(x - c t)`) solves
`IsUncoupledNonlocalMKdV g u` when `0 < k < 1`, `g < 0`, `B = k / (1 - k)`,
`c = (6 k - (1 + k²)) β²`, and `|g| A² = 4 k β²`. -/
theorem appendixBSolutionXVIII_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hc : c = (6 * k - (1 + k ^ 2)) * β ^ 2)
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiSn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have h1k : 1 - k ≠ 0 := by linarith
  have hB_pos : 0 < B := by rw [hB]; exact div_pos hk0 (by linarith)
  rw [abs_of_neg hg] at hgA
  set a₄ := 5 * B ^ 2 * k ^ 2 - B ^ 2 + 6 * B * k ^ 2
  set a₂ := -6 * B ^ 2 * k ^ 2 + 6 * B ^ 2 - 10 * B * k ^ 2 + 6 * B - 2 * k ^ 2
  set a₀ := 2 * B * k ^ 2 - 2 * B + k ^ 2 - 1
  refine isUncoupledNonlocalMKdV_of_jacobiCn_quotient hk hB_pos (ε := -1)
    (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB_pos)
    (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB_pos)
    (hasDerivAt_jacobiSn hk) (fun ξ ↦ by simp [jacobiSn_neg])
    (by ext ξ; rw [deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB_pos ξ])
    (fun ξ ↦ by
      convert (hasDerivAt_jacobiSn hk ξ).mul (hasDerivAt_poly_jacobiCn_sq hk a₄ a₂ a₀ ξ) using 1
      funext y; simp only [Pi.mul_apply]; ring)
    fun ξ ↦ ?_
  dsimp only [a₄, a₂, a₀]
  have hden : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  rw [show 1 + B * jacobiCn k ξ ^ 2 = B * jacobiCn k ξ ^ 2 + 1 by ring]
  field_simp [hden, h1k]; rw [hc, hB] at *; field_simp [h1k] at hgA ⊢
  rw [jacobiSn_sq_eq' k ξ]
  linear_combination
    6 * A * jacobiCn k ξ * jacobiDn k ξ * (1 - jacobiCn k ξ ^ 2) * (1 - k) ^ 2 *
      (1 + k - k * jacobiCn k ξ ^ 2) * hgA

/-- Rationalized real-shift periodic kink superposition identity for **Appendix B, Solution XVIII**
(for `B = Real.jacobiShiftParam k Δ`; for Eq. `(4.44)` verbatim with complex shift at
`B = k / (1 - k)`, see `appendixBSolutionXVIII_complexShift_superposition`):
`A sn(ξ, k) / (1 + B cn(ξ, k)²) = (A dn(Δ, k) / (2 cn(Δ, k))) (sn(ξ + Δ, k) + sn(ξ - Δ, k))`. -/
theorem appendixBSolutionXVIII_superposition {k A B β c Δ x t : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hcn : jacobiCn k Δ ≠ 0) :
    A * jacobiSn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) =
      (A * jacobiDn k Δ / (2 * jacobiCn k Δ)) *
        (jacobiSn k (β * (x - c * t) + Δ) + jacobiSn k (β * (x - c * t) - Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * (x - c * t)) ^ 2 ≠ 0 :=
    (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * (x - c * t)) Δ).ne'
  rw [hB, Real.jacobiSn_add_jacobiSn_sub hk (β * (x - c * t)) Δ]; field_simp [hdn, hcn, hden]

/-- Pointwise complex-shift two-kink superposition identity for **Appendix B, Solution XVIII**
(Eq. `(4.44)` verbatim as printed at `B = k / (1 - k)` and `|g| A² = 4 k β²`): for
`Δ = K(k) + i K'(k) / 2` (satisfying `sn(Δ, k) = 1 / √k`, `complexSn_quarterHalfShift`),
`u(x, t) = i √(m / |g|) β [sn(ξ + Δ, m) + sn(ξ - Δ, m)]` for all `x, t : ℝ`. -/
theorem appendixBSolutionXVIII_complexShift_superposition {k g A B β c : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hgA : |g| * A ^ 2 = 4 * k * β ^ 2) (hsign : 0 ≤ A * β) (x t : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    let ξ : ℝ := β * (x - c * t)
    ((A * jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2) : ℝ) : ℂ) =
      Complex.I * ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
        (JacobiElliptic.complexSn k ((ξ : ℂ) + Δ) +
          JacobiElliptic.complexSn k ((ξ : ℂ) - Δ)) := by
  intro Δ ξ
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  have hA : A = √(4 * k / |g|) * β :=
    eq_sqrt_div_mul_of_sq_eq hg (by positivity) hgA hsign
  have hcoeff : √(4 * k / |g|) = √(k ^ 2 / |g|) * (2 / √k) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt hk0.le]
    field_simp [hk0.ne', hg_pos.ne']
    ring
  rw [complexSn_add_add_sub_quarterHalfShift hk0 hk1 ξ]
  have hreal :
      ((A * jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2) : ℝ) : ℂ) =
        ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / √k * (jacobiSn k ξ / (1 + k / (1 - k) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [hB, hA, hcoeff]; ring :
      A * jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2) =
        (√(k ^ 2 / |g|) * β) *
          (2 / √k * (jacobiSn k ξ / (1 + k / (1 - k) * jacobiCn k ξ ^ 2))))
  rw [hreal]
  calc
    ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
        ((2 / √k * (jacobiSn k ξ / (1 + k / (1 - k) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ)
      = -(Complex.I * Complex.I) * (((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / √k * (jacobiSn k ξ / (1 + k / (1 - k) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ)) := by
          rw [Complex.I_mul_I]; ring
    _ = Complex.I * ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
          (-Complex.I * ((2 / √k * (jacobiSn k ξ /
            (1 + k / (1 - k) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ)) := by ring

/-- Exact complex-shift verification for **Appendix B, Solution XVIII** (Eq. `(4.44)`):
for a complex shift `Δ` with `sn²(Δ, k) = 1 / k`, `cn²(Δ, k) = -(1 - k) / k`, and
`dn²(Δ, k) = 1 - k`, the elliptic shift ratio equals `k / (1 - k)` and
`-(A dn(Δ, k) / (2 cn(Δ, k)))² = k² β² / |g| = m β² / |g|`, confirming the exact prefactor
`i √(m / |g|) β` in Eq. `(4.44)`. -/
theorem appendixBSolutionXVIII_complexShift_coeff {k g A β : ℝ} {snΔ cnΔ dnΔ : ℂ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hgA : |g| * A ^ 2 = 4 * k * β ^ 2)
    (hsn : snΔ ^ 2 = (k : ℂ)⁻¹) (hcn : cnΔ ^ 2 = -((1 - (k : ℂ)) / k))
    (hdn : dnΔ ^ 2 = (1 - k : ℂ)) :
    ((k : ℂ) ^ 2 * snΔ ^ 2 / dnΔ ^ 2 = ((k / (1 - k) : ℝ) : ℂ)) ∧
      (-(((A : ℂ) * dnΔ / (2 * cnΔ)) ^ 2) = ((k ^ 2 * β ^ 2 / |g| : ℝ) : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have h1k_ne : (1 - (k : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hg_ne : ((|g| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hg.ne).ne'
  have hgA_c : ((|g| : ℝ) : ℂ) * (A : ℂ) ^ 2 = 4 * (k : ℂ) * (β : ℂ) ^ 2 := by exact_mod_cast hgA
  refine ⟨by rw [hsn, hdn]; push_cast; field_simp [hk_ne, h1k_ne], ?_⟩
  calc -(((A : ℂ) * dnΔ / (2 * cnΔ)) ^ 2)
      = -((A : ℂ) ^ 2 * (1 - (k : ℂ)) / (4 * (-((1 - (k : ℂ)) / (k : ℂ))))) := by
        rw [div_pow, mul_pow, mul_pow, hdn, hcn]; norm_num
    _ = ((|g| : ℝ) : ℂ) * (A : ℂ) ^ 2 * (k : ℂ) / (4 * ((|g| : ℝ) : ℂ)) := by
        field_simp [hk_ne, h1k_ne, hg_ne]
    _ = ((k ^ 2 * β ^ 2 / |g| : ℝ) : ℂ) := by
        rw [hgA_c]; push_cast; field_simp [hg_ne]

/-- Non-vacuity witness for **Appendix B, Solution XVIII** at
`k = 1/4, B = 1/3, g = -1, β = 1, A = 1, c = 7/16`. -/
theorem appendixBSolutionXVIII_exists :
    ∃ k g A B β c : ℝ, 0 < k ∧ k < 1 ∧ g < 0 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiSn k (β * (x - c * t)) /
          (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) :=
  ⟨1 / 4, -1, 1, 1 / 3, 1, 7 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, appendixBSolutionXVIII_isUncoupledNonlocalMKdV (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution XIX** (Eqs. `(4.45)`–`(4.46)`):
`u(x,t) = A sn(ξ, k) cn(ξ, k) / (1 + B cn(ξ, k)²)` (`ξ = β(x - c t)`) solves
`IsUncoupledNonlocalMKdV g u` when `k² < 1`, `g < 0`,
`B = (1 - √(1 - k²)) / √(1 - k²)`, `c = (2 - k² - 6 √(1 - k²)) β²`, and
`|g| A² = 4 (1 - √(1 - k²))² β² / √(1 - k²)`. -/
theorem appendixBSolutionXIX_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk1 : k ^ 2 < 1) (hg : g < 0)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hc : c = (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : |g| * A ^ 2 = 4 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiSn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  by_cases hk0_eq : k ^ 2 = 0
  · rw [hk0_eq] at hgA; norm_num at hgA
    have hA0 : A = 0 := hgA.resolve_left hg.ne
    have hzero : (fun x t ↦ A * jacobiSn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) = fun _ _ ↦ (0 : ℝ) := by
      ext x t; simp [hA0]
    rw [hzero]
    have hdc : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    exact ⟨fun _ ↦ differentiable_const 0, fun _ ↦ differentiable_const 0,
      fun _ ↦ by rw [hdc]; exact differentiable_const 0,
      fun _ ↦ by rw [hdc, hdc]; exact differentiable_const 0,
      fun _ _ ↦ by simp [deriv_const]⟩
  set r := √(1 - k ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (sub_pos.mpr hk1)
  have hr_lt1 : r < 1 := (sqrt_lt' one_pos).mpr
    (by linarith [lt_of_le_of_ne (sq_nonneg k) (Ne.symm hk0_eq)])
  have hr2 : r ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk1.le)
  have hB_pos : 0 < B := by rw [hB]; exact div_pos (by linarith) hr_pos
  rw [abs_of_neg hg] at hgA
  rw [show (fun x t ↦ A * jacobiSn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
      (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) = fun x t ↦ A * (jacobiSn k (β * (x - c * t)) *
      jacobiCn k (β * (x - c * t))) / (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) by ext x t; ring]
  set a₄ := B ^ 2 * k ^ 2 + 2 * B * k ^ 2
  set a₂ := -2 * B ^ 2 * k ^ 2 + 2 * B ^ 2 - 10 * B * k ^ 2 + 4 * B - 6 * k ^ 2
  set a₀ := 6 * B * k ^ 2 - 6 * B + 5 * k ^ 2 - 4
  refine isUncoupledNonlocalMKdV_of_jacobiCn_quotient hk1 hB_pos (ε := -1)
    (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB_pos)
    (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB_pos)
    (fun y ↦ (hasDerivAt_jacobiSn hk1 y).mul (hasDerivAt_jacobiCn hk1 y))
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiCn_neg])
    (by ext ξ; rw [deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hB_pos ξ])
    (fun ξ ↦ by
      convert ((hasDerivAt_jacobiCn hk1 ξ).mul (hasDerivAt_jacobiSn hk1 ξ)).mul
        (hasDerivAt_poly_jacobiCn_sq hk1 a₄ a₂ a₀ ξ) using 1
      funext y; simp only [Pi.mul_apply]; ring)
    fun ξ ↦ ?_
  dsimp only [a₄, a₂, a₀]
  have hden : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  rw [show 1 + B * jacobiCn k ξ ^ 2 = B * jacobiCn k ξ ^ 2 + 1 by ring]
  field_simp [hden, hr_pos.ne']; rw [hc, hB] at *; field_simp [hr_pos.ne'] at hgA ⊢
  simp only [Pi.mul_apply]; ring_nf
  rw [show jacobiSn k ξ ^ 4 = (jacobiSn k ξ ^ 2) ^ 2 by ring, jacobiSn_sq_eq' k ξ,
    show k ^ 2 = 1 - r ^ 2 by linarith]
  linear_combination
    6 * A * jacobiDn k ξ * (1 - jacobiCn k ξ ^ 2) * jacobiCn k ξ ^ 2 * r *
      (((1 - r) * jacobiCn k ξ ^ 2 + r) * (2 * jacobiCn k ξ ^ 2 - 1) +
        2 * (1 - r) * jacobiCn k ξ ^ 2 * (1 - jacobiCn k ξ ^ 2)) * hgA

/-- Half-quarter-period pulse superposition identity for **Appendix B, Solution XIX**
(Eq. `(4.47)`):
`(β / √|g|) (dn(ξ - K(k)/2, k) - dn(ξ + K(k)/2, k)) = A sn(ξ, k) cn(ξ, k) / (1 + B cn(ξ, k)²)`
when `0 ≤ A`, `0 ≤ β`, `g < 0`, `B = (1 - √(1 - k²)) / √(1 - k²)`, and
`|g| A² = 4 (1 - √(1 - k²))² β² / √(1 - k²)`. -/
theorem appendixBSolutionXIX_superposition {k g A B β c x t : ℝ}
    (hk1 : k ^ 2 < 1) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hg : g < 0)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hgA : |g| * A ^ 2 = 4 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)) :
    (β / √|g|) *
        (jacobiDn k (β * (x - c * t) - legendreK k / 2) -
          jacobiDn k (β * (x - c * t) + legendreK k / 2)) =
      A * jacobiSn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) := by
  have hr_pos : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk1)
  have hr_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk1.le)
  rw [Real.jacobiDn_sub_sub_jacobiDn_add hk1 (β * (x - c * t)) (legendreK k / 2),
    jacobiShiftParam_legendreK_div_two hk1, ← hB, Real.jacobiDn_legendreK_div_two hk1,
    sq_sqrt hr_pos.le]
  have hnonneg : 0 ≤ (β / √|g|) * (2 * k ^ 2 * jacobiSn k (legendreK k / 2) *
      jacobiCn k (legendreK k / 2) / √(1 - k ^ 2)) := by
    rw [Real.jacobiSn_legendreK_div_two hk1, Real.jacobiCn_legendreK_div_two hk1]; positivity
  have hcoeff : (β / √|g|) * (2 * k ^ 2 * jacobiSn k (legendreK k / 2) *
      jacobiCn k (legendreK k / 2) / √(1 - k ^ 2)) = A := by
    rw [← sqrt_sq hnonneg, ← sqrt_sq hA]; congr 1
    rw [mul_pow, div_pow, div_pow, sq_sqrt (abs_nonneg g), mul_pow, mul_pow,
      Real.jacobiSn_legendreK_div_two_sq hk1, Real.jacobiCn_legendreK_div_two_sq hk1]
    generalize hr_eq : √(1 - k ^ 2) = r at hr_pos hr_sq hgA ⊢
    have h1r : 1 + r ≠ 0 := by positivity
    field_simp [(abs_pos.mpr hg.ne).ne', hr_pos.ne', h1r] at hgA ⊢
    rw [show k ^ 4 = (1 - r ^ 2) ^ 2 by linear_combination (k ^ 2 + (1 - r ^ 2)) * hr_sq]
    linear_combination -(1 + r) ^ 2 * hgA
  rw [← hcoeff]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Non-vacuity witness for **Appendix B, Solution XIX** at
`k = √3/2, B = 1, g = -1, β = 1, A = √2, c = -7/4`. -/
theorem appendixBSolutionXIX_exists :
    ∃ k g A B β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ g < 0 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiSn k (β * (x - c * t)) * jacobiCn k (β * (x - c * t)) /
          (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  have hk3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hr : √(1 - (√3 / 2) ^ 2) = 1 / 2 := by
    rw [hk3, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨√3 / 2, -1, √2, 1, 1, -7 / 4, by rw [hk3]; norm_num, by rw [hk3]; norm_num,
    by norm_num, by norm_num, by norm_num, sqrt_ne_zero'.mpr (by norm_num),
    appendixBSolutionXIX_isUncoupledNonlocalMKdV (by rw [hk3]; norm_num)
      (by norm_num) (by rw [hr]; norm_num) (by rw [hr, hk3]; norm_num)
      (by rw [hr, sq_sqrt (by norm_num)]; norm_num)⟩

/-- **Appendix B, Solution XX** (Eqs. `(4.48)`–`(4.49)`):
`u(x,t) = A dn(ξ, k) / (1 + B cn(ξ, k)²)` (`ξ = β(x - c t)`) solves
`IsUncoupledNonlocalMKdV g u` when `k² < 1`,
`B = (1 - √(1 - k²)) / √(1 - k²)`, `c = (2 - k² + 6 √(1 - k²)) β²`, and
`g A² = 4 β² / √(1 - k²)` (with `0 < k²` and `g > 0` for non-constant `A, β ≠ 0`). -/
theorem appendixBSolutionXX_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk1 : k ^ 2 < 1)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hc : c = (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : g * A ^ 2 = 4 * β ^ 2 / √(1 - k ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  by_cases hk0_eq : k ^ 2 = 0
  · rw [hk0_eq] at hB; norm_num at hB
    have hconst : (fun x t : ℝ ↦ A * jacobiDn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) = fun _ _ ↦ A := by
      ext x t; rw [hB, jacobiDn_def, hk0_eq]; simp
    rw [hconst]
    have hdcA : deriv (fun _ : ℝ ↦ A) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    have hdc0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    exact ⟨fun _ ↦ differentiable_const A, fun _ ↦ differentiable_const A,
      fun _ ↦ by rw [hdcA]; exact differentiable_const 0,
      fun _ ↦ by rw [hdcA, hdc0]; exact differentiable_const 0,
      fun _ _ ↦ by simp [deriv_const]⟩
  set r := √(1 - k ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (sub_pos.mpr hk1)
  have hr_lt1 : r < 1 := (sqrt_lt' one_pos).mpr
    (by linarith [lt_of_le_of_ne (sq_nonneg k) (Ne.symm hk0_eq)])
  have hr2 : r ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk1.le)
  have hB_pos : 0 < B := by rw [hB]; exact div_pos (by linarith) hr_pos
  set a₄ := 5 * B ^ 2 * k ^ 2 - 4 * B ^ 2 + 6 * B * k ^ 2
  set a₂ := -6 * B ^ 2 * k ^ 2 + 6 * B ^ 2 - 10 * B * k ^ 2 + 4 * B - 2 * k ^ 2
  set a₀ := 2 * B * k ^ 2 - 2 * B + k ^ 2
  refine isUncoupledNonlocalMKdV_of_jacobiCn_quotient hk1 hB_pos (ε := 1)
    (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB_pos)
    (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB_pos)
    (hasDerivAt_jacobiDn hk1) (fun ξ ↦ by simp [jacobiDn_neg])
    (by ext ξ; rw [deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hB_pos ξ]
        dsimp only [a₄, a₂, a₀]; simp only [Pi.mul_apply]; ring)
    (fun ξ ↦ (hasDerivAt_jacobiDn hk1 ξ).mul (hasDerivAt_poly_jacobiCn_sq hk1 a₄ a₂ a₀ ξ))
    fun ξ ↦ ?_
  dsimp only [a₄, a₂, a₀]
  have hden : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by have := sq_nonneg (jacobiCn k ξ); positivity
  rw [show 1 + B * jacobiCn k ξ ^ 2 = B * jacobiCn k ξ ^ 2 + 1 by ring]
  field_simp [hden, hr_pos.ne']; rw [hc, hB] at *; field_simp [hr_pos.ne'] at hgA ⊢
  simp only [Pi.mul_apply]; ring_nf
  rw [show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, jacobiDn_sq_eq' hk1 ξ,
    show k ^ 4 = (k ^ 2) ^ 2 by ring, show k ^ 2 = 1 - r ^ 2 by linarith]
  field_simp [hr_pos.ne']
  linear_combination
    6 * A * jacobiSn k ξ * jacobiCn k ξ * r * (1 - r) ^ 2 *
      (r ^ 2 + (1 - r ^ 2) * jacobiCn k ξ ^ 2) * ((1 + r) * jacobiCn k ξ ^ 2 - r) * hgA

/-- Half-quarter-period pulse superposition identity for **Appendix B, Solution XX**
(corrected Eq. `(4.50)` with prefactor `1 / √g` and traveling phase `ξ = β(x - c t)`):
`(β / √g) (dn(ξ + K(k)/2, k) + dn(ξ - K(k)/2, k)) = A dn(ξ, k) / (1 + B cn(ξ, k)²)`
when `0 ≤ A`, `0 ≤ β`, `0 < g`, `B = (1 - √(1 - k²)) / √(1 - k²)`, and
`g A² = 4 β² / √(1 - k²)`. -/
theorem appendixBSolutionXX_superposition {k g A B β c x t : ℝ}
    (hk1 : k ^ 2 < 1) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hg : 0 < g)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hgA : g * A ^ 2 = 4 * β ^ 2 / √(1 - k ^ 2)) :
    (β / √g) *
        (jacobiDn k (β * (x - c * t) + legendreK k / 2) +
          jacobiDn k (β * (x - c * t) - legendreK k / 2)) =
      A * jacobiDn k (β * (x - c * t)) /
        (1 + B * jacobiCn k (β * (x - c * t)) ^ 2) := by
  have hr_pos : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk1)
  rw [Real.jacobiDn_add_jacobiDn_sub hk1 (β * (x - c * t)) (legendreK k / 2),
    jacobiShiftParam_legendreK_div_two hk1, ← hB]
  have hdn_pos : 0 < jacobiDn k (legendreK k / 2) := jacobiDn_pos hk1 (legendreK k / 2)
  have hnonneg : 0 ≤ (β / √g) * (2 / jacobiDn k (legendreK k / 2)) := by positivity
  have hcoeff : (β / √g) * (2 / jacobiDn k (legendreK k / 2)) = A := by
    rw [← sqrt_sq hnonneg, ← sqrt_sq hA]; congr 1
    rw [mul_pow, div_pow, div_pow, sq_sqrt hg.le, Real.jacobiDn_legendreK_div_two hk1,
      sq_sqrt hr_pos.le]
    field_simp [hg.ne', hr_pos.ne'] at hgA ⊢; linarith [hgA]
  rw [← hcoeff]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Non-vacuity witness for **Appendix B, Solution XX** at
`k = √3/2, B = 1, g = 1, β = 1, A = 2 * √2, c = 17/4`. -/
theorem appendixBSolutionXX_exists :
    ∃ k g A B β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)) /
          (1 + B * jacobiCn k (β * (x - c * t)) ^ 2)) := by
  have hk3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hr : √(1 - (√3 / 2) ^ 2) = 1 / 2 := by
    rw [hk3, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨√3 / 2, 1, 2 * √2, 1, 1, 17 / 4, by rw [hk3]; norm_num, by rw [hk3]; norm_num,
    by norm_num, by norm_num, by norm_num, by positivity,
    appendixBSolutionXX_isUncoupledNonlocalMKdV (by rw [hk3]; norm_num)
      (by rw [hr]; norm_num) (by rw [hr, hk3]; norm_num)
      (by rw [hr, mul_pow, sq_sqrt (by norm_num)]; norm_num)⟩

/-- **Appendix B, Superposed Solution XXI** (Eqs. `(4.51)`–`(4.52)`, with general `g < 0`
scaling and corrected parameter relation):
`u(x,t) = 1 - A / (B + cosh(β(x - c t))²)` solves `IsUncoupledNonlocalMKdV g u` when
`B > 0`, `g < 0`, `c = 4 β² + 6 g` (`c = 4 β² - 6` when `g = -1`),
`|g| A = (2 B + 1) β²`, and `|g| A² = 4 B (B + 1) β²` (so `β² = 4 B (B + 1) |g| / (2 B + 1)²`). -/
theorem appendixBSolutionXXI_isUncoupledNonlocalMKdV {g A B β c : ℝ}
    (hB : 0 < B) (hg : g < 0) (hc : c = 4 * β ^ 2 + 6 * g)
    (hlin : |g| * A = (2 * B + 1) * β ^ 2)
    (hquad : |g| * A ^ 2 = 4 * B * (B + 1) * β ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  rw [abs_of_neg hg] at hlin hquad
  rw [show (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2)) = fun x t ↦
    1 * (1 : ℝ) + (-A) * hypInvProfile B 1 (β * (x - c * t)) by
    ext x t; simp only [hypInvProfile_apply, div_eq_mul_inv, one_mul]; ring]
  refine isUncoupledNonlocalMKdV_of_linComb_traveling_wave
    (F₁ := fun _ ↦ (1 : ℝ)) (F₂ := hypInvProfile B 1) (ε := 1)
    (differentiable_const (1 : ℝ)) (by rw [deriv_const']; exact differentiable_const (0 : ℝ))
    (by rw [deriv_const', deriv_const']; exact differentiable_const (0 : ℝ))
    (differentiable_hypInvProfile hB 1) (differentiable_deriv_hypInvProfile hB 1)
    (differentiable_deriv_deriv_hypInvProfile hB 1)
    (fun _ ↦ by ring) (fun ξ ↦ by simp) fun ξ ↦ ?_
  rw [deriv_const', deriv_const', deriv_const', deriv_hypInvProfile hB 1 ξ,
    deriv_deriv_deriv_hypInvProfile hB 1 ξ, hypInvProfile_apply]
  field_simp [add_cosh_sq_ne_zero hB (1 * ξ)]; set ch := cosh ξ; set sh := sinh ξ
  linear_combination -2 * A * ch * sh * (B + ch ^ 2) ^ 2 * hc +
    24 * A * ch * sh * (B + ch ^ 2) * hlin - 12 * A * ch * sh * hquad

/-- Hyperbolic kink-antikink superposition identity for **Appendix B, Solution XXI**
(Eq. `(4.53)`): when `0 < B`, `g < 0`, `sinh Δ = √B`, and
`√|g| * A = 2 * √(B * (B + 1)) * β`,
`1 - A / (B + cosh ξ²) = 1 - (β / √|g|) (tanh(ξ + Δ) - tanh(ξ - Δ))`. -/
theorem appendixBSolutionXXI_superposition {g A B β c Δ x t : ℝ}
    (hB : 0 < B) (hg : g < 0) (hΔ : sinh Δ = √B)
    (hamp : √|g| * A = 2 * √(B * (B + 1)) * β) :
    1 - A / (B + cosh (β * (x - c * t)) ^ 2) =
      1 - (β / √|g|) *
        (tanh (β * (x - c * t) + Δ) - tanh (β * (x - c * t) - Δ)) := by
  have hsh2 : sinh Δ ^ 2 = B := by rw [hΔ, sq_sqrt hB.le]
  have hch : cosh Δ = √(B + 1) := by
    rw [← sqrt_sq (cosh_pos Δ).le]; congr 1; linarith [cosh_sq_sub_sinh_sq Δ]
  rw [Real.tanh_add_sub_tanh_sub (β * (x - c * t)) Δ, sinh_two_mul, hsh2, hΔ, hch]
  have hg_pos : 0 < √|g| := sqrt_pos.mpr (abs_pos.mpr hg.ne)
  have hcoeff : A = (β / √|g|) * (2 * √B * √(B + 1)) := by
    field_simp [hg_pos.ne']; rw [mul_comm A, hamp, sqrt_mul hB.le]; ring
  rw [hcoeff]; ring

/-- Non-vacuity witness for **Appendix B, Solution XXI** at
`B = 1, g = -1, β = 2 * √2 / 3, A = 8 / 3, c = -22 / 9`. -/
theorem appendixBSolutionXXI_exists :
    ∃ g A B β c : ℝ, 0 < B ∧ g < 0 ∧ A ≠ 0 ∧ β ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  have hβ2 : (2 * √2 / 3) ^ 2 = 8 / 9 := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num
  refine ⟨-1, 8 / 3, 1, 2 * √2 / 3, -22 / 9, by norm_num, by norm_num, by norm_num,
    by positivity, appendixBSolutionXXI_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)
      (by rw [hβ2]; norm_num) (by rw [hβ2]; norm_num) (by rw [hβ2]; norm_num)⟩

end Papers.arxiv_2209_06976
