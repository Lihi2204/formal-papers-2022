module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.BlowUpGammaLtThree

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit `C¹` Non-Vacuity Witnesses for Theorem 2.3 (`1 < γ < 3`, `λ ≠ 1`)

Constructs explicit smooth `C¹` initial data `(τ₀, u₀)` jointly inhabiting the exact explicit
thresholds `thm1_4_K3` and `thm1_4_K4` (at `ε = 1 / 100`, matching `thm1_4` and `thm1_4_explicit`)
under the full `C¹` bound `InitBound110` across three distinct parameter regimes—undamped Case 1,
damped Case 1, and the new two-phase damped regime `α > 0, λ < α(γ - 1)/(γ - 3) < 0`—together
with universal-parameter inhabitation under the one-sided rarefaction bound `InitOneSided`. All
results are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.thm1_4_init110_inhabited_undamped`: Joint `InitBound110` witness at
  `K = 1, γ = 3 / 2, α = 0, λ = 0, C₀ = 4`.
- `Papers.arxiv_2201_07957.thm1_4_init110_inhabited_damped_case1`: Joint `InitBound110` witness
  at `K = 1, γ = 2, α = 1, λ = 0, C₀ = 10`.
- `Papers.arxiv_2201_07957.thm1_4_init110_inhabited_two_phase`: Joint `InitBound110` witness in
  the new two-phase regime `K = 1 / 2, γ = 2, α = 1 / 100, λ = -1 / 50, C₀ = 4`.
- `Papers.arxiv_2201_07957.thm1_4_oneSided_hypotheses_inhabited`, `thm1_4_hypotheses_inhabited`:
  Universal-parameter `InitOneSided` witnesses for Theorem 2.3 (`\ref{thm1.4}`).

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorem 2.3
  (`\ref{thm1.4}`, eqs. `\eqref{1.10}`, `\eqref{1.12}`–`\eqref{1.13}`).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set

/-- Auxiliary `InitBound110` construction for constant `τ₀ ≡ τ_c` and `u₀(x) = -C₀ sin x`. -/
private lemma init110_const_sin {C₀ τ_c : ℝ} (hC₀ : 0 < C₀) (hτ_lo : C₀⁻¹ < τ_c)
    (hτ_hi : τ_c ≤ C₀) :
    ContDiff ℝ 1 (fun _ : ℝ ↦ τ_c) ∧
    ContDiff ℝ 1 (fun x : ℝ ↦ -C₀ * Real.sin x) ∧
    InitBound110 C₀ (fun _ ↦ τ_c) (fun x ↦ -C₀ * Real.sin x) ∧
    deriv (fun x : ℝ ↦ -C₀ * Real.sin x) 0 = -C₀ := by
  have hdu : ∀ x, HasDerivAt (fun ξ : ℝ ↦ -C₀ * Real.sin ξ) (-C₀ * Real.cos x) x := fun x ↦
    (Real.hasDerivAt_sin x).const_mul (-C₀)
  refine ⟨contDiff_const, contDiff_const.mul (Real.contDiff_sin.of_le le_top),
    { pos_C₀ := hC₀
      abs_u₀_le := fun x ↦ by
        rw [abs_mul, abs_neg, abs_of_pos hC₀]
        calc C₀ * |Real.sin x| ≤ C₀ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) hC₀.le
          _ = C₀ := mul_one _
      abs_deriv_u₀_le := fun x ↦ by
        rw [(hdu x).deriv, abs_mul, abs_neg, abs_of_pos hC₀]
        calc C₀ * |Real.cos x| ≤ C₀ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) hC₀.le
          _ = C₀ := mul_one _
      abs_τ₀_le := fun _ ↦ abs_le.mpr ⟨by linarith [inv_pos.mpr hC₀], hτ_hi⟩
      abs_deriv_τ₀_le := fun x ↦ by
        rw [deriv_const x τ_c, abs_zero]; exact hC₀.le
      inv_lt_τ₀ := fun _ ↦ hτ_lo },
    by rw [(hdu 0).deriv, Real.cos_zero, mul_one]⟩

/-- Elementary bound `Real.exp x ≤ 2` for `x ≤ 1 / 2`. -/
private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hx
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    rw [Real.exp_neg] at h2
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
    rw [inv_inv] at hinv
    linarith
  exact h1.trans h3

/-- Joint `InitBound110` non-vacuity of `thm1_4_explicit` (and `thm1_4`, at `ε = 1 / 100`) in the
undamped Case 1 regime `K = 1, γ = 3 / 2, α = 0, λ = 0, C₀ = 4`: `τ₀ ≡ 1`, `u₀(x) = -4 sin x`
satisfies `InitBound110 4` and both compression inequalities (1.12) and (1.13) at `x₀ = 0`. -/
theorem thm1_4_init110_inhabited_undamped :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound110 4 τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun 1 (3 / 2) (τ₀ ξ)) 0 <
        thm1_4_K3 1 (3 / 2) 4 (1 / 100) *
            (phiFun 1 (3 / 2) (τ₀ 0)) ^ (-(2 / (3 / 2 - 1) : ℝ)) -
          thm1_4_K4 1 (3 / 2) 0 0 4 (init110SlopeBound 1 (3 / 2) 4) (1 / 100) *
            (phiFun 1 (3 / 2) (τ₀ 0)) ^ (-((3 / 2 + 1) / (2 * (3 / 2 - 1)) : ℝ)) ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun 1 (3 / 2) (τ₀ ξ)) 0 <
        thm1_4_K3 1 (3 / 2) 4 (1 / 100) *
            (phiFun 1 (3 / 2) (τ₀ 0)) ^ (-(2 / (3 / 2 - 1) : ℝ)) -
          thm1_4_K4 1 (3 / 2) 0 0 4 (init110SlopeBound 1 (3 / 2) 4) (1 / 100) *
            (phiFun 1 (3 / 2) (τ₀ 0)) ^ (-((3 / 2 + 1) / (2 * (3 / 2 - 1)) : ℝ)) := by
  obtain ⟨hcdτ, hcdu, hinit, hdu0⟩ :=
    init110_const_sin (C₀ := 4) (τ_c := 1) (by norm_num) (by norm_num) (by norm_num)
  have hK3_pos : 0 < thm1_4_K3 1 (3 / 2) 4 (1 / 100) :=
    thm1_4_K3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hN_eq : thm1_4_N 1 (3 / 2) 0 0 4 (init110SlopeBound 1 (3 / 2) 4) (1 / 100) = 1 / 100 := by
    rw [thm1_4_N_apply, ite_eq_left (by norm_num)]
  have hE0 : riccatiExp (3 / 2) 0 0 0 = 1 := by simp [riccatiExp_apply]
  have hK4_eq : thm1_4_K4 1 (3 / 2) 0 0 4 (init110SlopeBound 1 (3 / 2) 4) (1 / 100) = 1 / 50 := by
    rw [thm1_4_K4_apply, hN_eq, hE0]; norm_num
  have hφ_gt1 : 1 < phiFun 1 (3 / 2) 1 := by
    rw [phiFun_apply, Real.one_rpow, mul_one, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    have hsq : 1 < Real.sqrt (1 * (3 / 2 : ℝ)) := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hφ_pow_le1 : (phiFun 1 (3 / 2) 1) ^ (-((3 / 2 + 1) / (2 * (3 / 2 - 1)) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hφ_gt1.le (by norm_num)
  have hterm1_pos :
      0 < thm1_4_K3 1 (3 / 2) 4 (1 / 100) * (phiFun 1 (3 / 2) 1) ^ (-(2 / (3 / 2 - 1) : ℝ)) :=
    mul_pos hK3_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hφ_gt1) _)
  have hdφ0 : deriv (fun _ : ℝ ↦ phiFun 1 (3 / 2) 1) 0 = 0 := deriv_const 0 _
  refine ⟨fun _ ↦ 1, fun x ↦ -4 * Real.sin x, hcdτ, hcdu, hinit, ?_, ?_⟩
  · dsimp only; rw [hdu0, hdφ0, add_zero, hK4_eq]; linarith
  · dsimp only; rw [hdu0, hdφ0, sub_zero, hK4_eq]; linarith

/-- Joint `InitBound110` non-vacuity of `thm1_4_explicit` (and `thm1_4`, at `ε = 1 / 100`) in the
damped Case 1 regime `K = 1, γ = 2, α = 1, λ = 0, C₀ = 10`: `τ₀ ≡ 1 / 8`, `u₀(x) = -10 sin x`
satisfies `InitBound110 10` and both compression inequalities (1.12) and (1.13) at `x₀ = 0`. -/
theorem thm1_4_init110_inhabited_damped_case1 :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound110 10 τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun 1 2 (τ₀ ξ)) 0 <
        thm1_4_K3 1 2 10 (1 / 100) * (phiFun 1 2 (τ₀ 0)) ^ (-(2 / (2 - 1) : ℝ)) -
          thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) *
            (phiFun 1 2 (τ₀ 0)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun 1 2 (τ₀ ξ)) 0 <
        thm1_4_K3 1 2 10 (1 / 100) * (phiFun 1 2 (τ₀ 0)) ^ (-(2 / (2 - 1) : ℝ)) -
          thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) *
            (phiFun 1 2 (τ₀ 0)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) := by
  obtain ⟨hcdτ, hcdu, hinit, hdu0⟩ :=
    init110_const_sin (C₀ := 10) (τ_c := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hK3_pos : 0 < thm1_4_K3 1 2 10 (1 / 100) :=
    thm1_4_K3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hN_eq : thm1_4_N 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) = 1 / 100 := by
    rw [thm1_4_N_apply, ite_eq_left (by norm_num)]
  have hE0_inv : (riccatiExp 2 1 0 0)⁻¹ ≤ 32 := by
    rw [riccatiExp_apply, add_zero, Real.one_rpow, mul_one, ← Real.exp_neg]
    have hexp_eq : -((1 * (3 * (2 : ℝ) - 1)) / (2 * (2 - 3) * (1 - 0))) = 5 * (1 / 2) := by
      norm_num
    rw [hexp_eq, show (5 : ℝ) * (1 / 2) = (5 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (Real.exp (1 / 2)) ^ 5 ≤ (2 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_two_of_le_half le_rfl) 5
      _ = 32 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkc_val : kC 1 2 = 1 / 16 := by
    have hkt : kTau 1 2 = 8 := by
      rw [kTau_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [kC_def, hkt]
    have h8 : (8 : ℝ) ^ (-(2 + 1) / 2 : ℝ) = (16 * Real.sqrt 2)⁻¹ := by
      rw [show -(2 + 1) / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (8 : ℝ) ^ (3 / 2 : ℝ) = 8 * Real.sqrt 8 by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow],
        show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), hsqrt4]
      ring_nf
    rw [one_mul, h8]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hφ10_ge : (1 / 4 : ℝ) ≤ phiFun 1 2 10 := by
    rw [phiFun_apply, show -(2 - 1) / 2 = -(1 / 2 : ℝ) by norm_num,
      show (2 - 1 : ℝ) = 1 by norm_num, div_one,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt (1 * 2) := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have hsq10 : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hinv : (1 / 4 : ℝ) ≤ (Real.sqrt 10)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq10
    calc (1 / 4 : ℝ) = 1 * (1 / 4) := by norm_num
      _ ≤ (2 * Real.sqrt (1 * 2)) * (Real.sqrt 10)⁻¹ :=
        mul_le_mul (by linarith) hinv (by norm_num) (by linarith)
  have hφ10_pow : (phiFun 1 2 10) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) ≤ 2 := by
    have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) hφ10_ge
      (by norm_num : (2 - 3) / (2 * (2 - 1) : ℝ) ≤ 0)
    have hval : (1 / 4 : ℝ) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) = 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hK4_le : thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) ≤ 33 := by
    rw [thm1_4_K4_apply, hN_eq, hkc_val]
    have h1 : (1 / 100 : ℝ) * (riccatiExp 2 1 0 0)⁻¹ ≤ 32 / 100 := by linarith
    have h2 : (1 * (2 - 1) / (1 / 16 * (3 - 2))) *
        (phiFun 1 2 10) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) ≤ 32 := by linarith
    linarith
  have hφ8_val : phiFun 1 2 (1 / 8) = 8 := by
    rw [phiFun_apply, show -(2 - 1) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div' 1 (by norm_num),
      Real.sqrt_one, one_div, inv_inv, one_mul,
      show Real.sqrt 8 = 2 * Real.sqrt 2 by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), hsqrt4]]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h8_pow_lt : (8 : ℝ) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) < 1 / 16 := by
    rw [show -((2 + 1) / (2 * (2 - 1)) : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), one_div, inv_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num)]
    have hsq : (16 : ℝ) ^ 2 < ((8 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_two ((8 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) (3 / 2 : ℝ)]
  have hterm1_pos :
      0 < thm1_4_K3 1 2 10 (1 / 100) * (phiFun 1 2 (1 / 8)) ^ (-(2 / (2 - 1) : ℝ)) :=
    mul_pos hK3_pos (Real.rpow_pos_of_pos (by rw [hφ8_val]; norm_num) _)
  have hK4_pos : 0 < thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) :=
    thm1_4_K4_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hprod_lt : thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) *
      (phiFun 1 2 (1 / 8)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) < 33 / 16 := by
    rw [hφ8_val]
    calc thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) *
          (8 : ℝ) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ))
        < thm1_4_K4 1 2 1 0 10 (init110SlopeBound 1 2 10) (1 / 100) * (1 / 16) :=
          mul_lt_mul_of_pos_left h8_pow_lt hK4_pos
      _ ≤ 33 * (1 / 16) := by linarith
      _ = 33 / 16 := by ring
  have hdφ0 : deriv (fun _ : ℝ ↦ phiFun 1 2 (1 / 8)) 0 = 0 := deriv_const 0 _
  refine ⟨fun _ ↦ 1 / 8, fun x ↦ -10 * Real.sin x, hcdτ, hcdu, hinit, ?_, ?_⟩
  · dsimp only; rw [hdu0, hdφ0, add_zero]; linarith
  · dsimp only; rw [hdu0, hdφ0, sub_zero]; linarith

/-- Joint `InitBound110` non-vacuity of `thm1_4_explicit` (and `thm1_4`, at `ε = 1 / 100`) in the
new two-phase damped regime `α > 0`, `λ < α(γ - 1)/(γ - 3) < 0` with
`α(3γ - 1)/(2(3 - γ)) + λ ≥ 0` (`K = 1 / 2, γ = 2, α = 1 / 100, λ = -1 / 50, C₀ = 4`):
`τ₀ ≡ 4 / 9`, `u₀(x) = -4 sin x` satisfies `InitBound110 4` and both compression inequalities
(1.12) and (1.13) at `x₀ = 0`. -/
theorem thm1_4_init110_inhabited_two_phase :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound110 4 τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun (1 / 2) 2 (τ₀ ξ)) 0 <
        thm1_4_K3 (1 / 2) 2 4 (1 / 100) * (phiFun (1 / 2) 2 (τ₀ 0)) ^ (-(2 / (2 - 1) : ℝ)) -
          thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 (init110SlopeBound (1 / 2) 2 4) (1 / 100) *
            (phiFun (1 / 2) 2 (τ₀ 0)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun (1 / 2) 2 (τ₀ ξ)) 0 <
        thm1_4_K3 (1 / 2) 2 4 (1 / 100) * (phiFun (1 / 2) 2 (τ₀ 0)) ^ (-(2 / (2 - 1) : ℝ)) -
          thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 (init110SlopeBound (1 / 2) 2 4) (1 / 100) *
            (phiFun (1 / 2) 2 (τ₀ 0)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) := by
  obtain ⟨hcdτ, hcdu, hinit, hdu0⟩ :=
    init110_const_sin (C₀ := 4) (τ_c := 4 / 9) (by norm_num) (by norm_num) (by norm_num)
  set C₁ : ℝ := init110SlopeBound (1 / 2) 2 4
  set C : ℝ := densityConstLt3 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁
  set t₀ : ℝ := thm1_4_t0 2 (1 / 100) (-1 / 50)
  have hC_pos : 0 < C :=
    densityConstLt3_pos (-1 / 50) C₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht₀_pos : 0 < t₀ := thm1_4_t0_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK3_pos : 0 < thm1_4_K3 (1 / 2) 2 4 (1 / 100) :=
    thm1_4_K3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4_pow : (4 : ℝ) ^ ((2 + 1) / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hC₁_val : C₁ = 36 := by
    dsimp only [C₁]; rw [init110SlopeBound_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.sqrt_one, one_mul, h4_pow]; norm_num
  have hkc_val : kC (1 / 2) 2 = 1 / 8 := by
    have hkt : kTau (1 / 2) 2 = 4 := by
      rw [kTau_def, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one]; norm_num
    rw [kC_def, hkt, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one, one_mul,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hφ4_val : phiFun (1 / 2) 2 4 = 1 := by
    rw [phiFun_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hφ49_val : phiFun (1 / 2) 2 (4 / 9) = 3 := by
    rw [phiFun_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one,
      show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hH₀_le : eulerH (1 / 2) 2 4 ≤ 8 := by
    rw [eulerH_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.one_rpow]
    have h4q : (4 : ℝ) ^ ((3 - 2) / 4 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ ((3 - 2) / 4 : ℝ)
          ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    linarith
  have hcs_inv : Real.sqrt (soundSpeed (1 / 2) 2 (4 : ℝ)⁻¹) ≤ 3 := by
    rw [soundSpeed_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one, one_mul,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-(2 + 1) / 2 : ℝ) = (2 + 1) / 2 by norm_num, h4_pow,
      Real.sqrt_le_left (by norm_num)]
    norm_num
  have hC_inv_q : C ^ (-(1 / 4 : ℝ)) ≤ 28 := by
    have hAγ : 4 * ((1 / 2 : ℝ) * 2) ^ ((1 : ℝ) / 4) / (3 - 2) = 4 := by
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.one_rpow]; norm_num
    set M_val : ℝ := Real.sqrt (soundSpeed (1 / 2) 2 (4 : ℝ)⁻¹) * max C₁ 0 +
      ((1 / 100 : ℝ) - (-1 / 50)) * eulerH (1 / 2) 2 4
    have hB_pos : 0 < max (eulerH (1 / 2) 2 4) M_val / 4 :=
      div_pos (lt_of_lt_of_le (eulerH_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (le_max_left _ _)) (by norm_num)
    have hC_eq : C = ((max (eulerH (1 / 2) 2 4) M_val / 4) ^ (4 : ℝ))⁻¹ := by
      dsimp only [C, M_val]; rw [densityConstLt3_apply, ite_eq_right (by norm_num), hAγ]
      norm_num
    have hpow_eq : C ^ (-(1 / 4 : ℝ)) = max (eulerH (1 / 2) 2 4) M_val / 4 := by
      rw [hC_eq, Real.rpow_neg (inv_pos.mpr (Real.rpow_pos_of_pos hB_pos _)).le,
        Real.inv_rpow (Real.rpow_pos_of_pos hB_pos _).le, inv_inv,
        ← Real.rpow_mul hB_pos.le]
      norm_num
    have hM_le : M_val ≤ 112 := by
      dsimp only [M_val]; rw [hC₁_val, max_eq_left (by norm_num : (0 : ℝ) ≤ 36)]; linarith
    rw [hpow_eq]
    have hmax_le : max (eulerH (1 / 2) 2 4) M_val ≤ 112 := max_le (by linarith) hM_le
    linarith
  have h1t0_le : 1 + t₀ ≤ 2 := by
    have hrew : 1 + t₀ = (2 : ℝ) ^ (50 / 51 : ℝ) := by
      dsimp only [t₀]; rw [thm1_4_t0_apply]
      have hbase : (1 / 100 : ℝ) * (2 - 1) / (-1 / 50 * (2 - 3)) = (2 : ℝ)⁻¹ := by norm_num
      rw [hbase, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    rw [hrew]
    calc (2 : ℝ) ^ (50 / 51 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hexp_t0 : Real.exp (-(-1 / 50 : ℝ) * (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) / (1 - (-1 / 50))) ≤
      2 := by
    refine exp_le_two_of_le_half ?_
    have hpow : (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) ≤ 4 := by
      calc (1 + t₀) ^ (1 - (-1 / 50 : ℝ))
          ≤ (2 : ℝ) ^ (1 - (-1 / 50 : ℝ)) :=
            Real.rpow_le_rpow (by linarith) h1t0_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hden : (1 - (-1 / 50 : ℝ)) = 51 / 50 := by norm_num
    rw [show -(-1 / 50 : ℝ) * (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) / (1 - (-1 / 50)) =
      (1 / 51 : ℝ) * (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) by rw [hden]; ring]
    linarith
  set d_t0 : ℝ := densityBoundLt3 2 (-1 / 50) C t₀
  have hd_t0_pos : 0 < d_t0 := densityBoundLt3_pos hC_pos ht₀_pos.le
  have hd_inv_q : d_t0 ^ (-(1 / 4 : ℝ)) ≤ 84 := by
    set f_t0 : ℝ := 1 + Real.exp (-(-1 / 50 : ℝ) * (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) /
      (1 - (-1 / 50))) * t₀
    have hf_pos : 0 < f_t0 :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.exp_pos _).le ht₀_pos.le)
    have hd_eq : d_t0 = C * f_t0 ^ (-4 : ℝ) := by
      dsimp only [d_t0, f_t0]; rw [densityBoundLt3_apply, ite_eq_right (by norm_num)]; norm_num
    have hpow : d_t0 ^ (-(1 / 4 : ℝ)) = C ^ (-(1 / 4 : ℝ)) * f_t0 := by
      rw [hd_eq, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hf_pos.le _),
        ← Real.rpow_mul hf_pos.le]
      norm_num
    have hf_le : f_t0 ≤ 3 := by
      dsimp only [f_t0]
      have hmul : Real.exp (-(-1 / 50 : ℝ) * (1 + t₀) ^ (1 - (-1 / 50 : ℝ)) /
          (1 - (-1 / 50))) * t₀ ≤ 2 * 1 :=
        mul_le_mul hexp_t0 (by linarith) ht₀_pos.le (by norm_num)
      linarith
    rw [hpow]
    calc C ^ (-(1 / 4 : ℝ)) * f_t0 ≤ 28 * 3 :=
          mul_le_mul hC_inv_q hf_le hf_pos.le (by norm_num)
      _ = 84 := by norm_num
  have hsqrt_le :
      Real.sqrt (thm1_4_K3tilde (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ /
        thm1_4_K4tilde (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁) ≤ 8 := by
    rw [Real.sqrt_le_left (by norm_num)]
    rw [thm1_4_K3tilde_apply, thm1_4_K4tilde_apply, phiA2Const_apply, hkc_val]
    have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    have h2 : 2 * Real.sqrt ((1 / 2 : ℝ) * 2) / (2 - 1) = 2 := by rw [h1, Real.sqrt_one]; norm_num
    have h2_div : (2 : ℝ) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) /
        (2 : ℝ) ^ ((3 - 2) / (2 * (2 - 1)) : ℝ) = 1 / 2 := by
      rw [← Real.rpow_sub (by norm_num)]; norm_num
    have hd_div : d_t0 ^ ((2 - 3) / 4 : ℝ) / d_t0 ^ ((3 - 2) / 4 : ℝ) =
        (d_t0 ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [← Real.rpow_sub hd_t0_pos, sq, ← Real.rpow_add hd_t0_pos]; norm_num
    have h1t0_pow : (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) ≤ 2 := by
      calc (1 + t₀) ^ (-2 * (-1 / 50) : ℝ)
          ≤ (2 : ℝ) ^ (-2 * (-1 / 50) : ℝ) :=
            Real.rpow_le_rpow (by linarith) h1t0_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hratio_eq :
        (((-1 / 50 : ℝ) * (1 / 100) * (2 - 1) * (2 - 3)) / (1 / 8 * (2 - 3) ^ 2) *
            (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) *
            (2 * Real.sqrt ((1 / 2 : ℝ) * 2) / (2 - 1)) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) *
            d_t0 ^ ((2 - 3) / 4 : ℝ)) /
          ((1 / 8 * (2 + 1)) / (2 * (2 - 1)) *
            (2 * Real.sqrt ((1 / 2 : ℝ) * 2) / (2 - 1)) ^ ((3 - 2) / (2 * (2 - 1)) : ℝ) *
            d_t0 ^ ((3 - 2) / 4 : ℝ)) =
          (8 / 1875 : ℝ) * (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) * (d_t0 ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [h2]
      have hstep :
          (((-1 / 50 : ℝ) * (1 / 100) * (2 - 1) * (2 - 3)) / (1 / 8 * (2 - 3) ^ 2) *
              (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) *
              (2 : ℝ) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) * d_t0 ^ ((2 - 3) / 4 : ℝ)) /
            ((1 / 8 * (2 + 1)) / (2 * (2 - 1)) *
              (2 : ℝ) ^ ((3 - 2) / (2 * (2 - 1)) : ℝ) * d_t0 ^ ((3 - 2) / 4 : ℝ)) =
            (16 / 1875 : ℝ) * (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) *
              ((2 : ℝ) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) /
                (2 : ℝ) ^ ((3 - 2) / (2 * (2 - 1)) : ℝ)) *
              (d_t0 ^ ((2 - 3) / 4 : ℝ) / d_t0 ^ ((3 - 2) / 4 : ℝ)) := by ring
      rw [hstep, h2_div, hd_div]; ring
    have hgoal_eq :
        (((-1 / 50 : ℝ) * (1 / 100) * (2 - 1) * (2 - 3)) / (1 / 8 * (2 - 3) ^ 2) *
            (1 + thm1_4_t0 2 (1 / 100) (-1 / 50)) ^ (-2 * (-1 / 50) : ℝ) *
            (2 * Real.sqrt ((1 / 2 : ℝ) * 2) / (2 - 1)) ^ ((2 - 3) / (2 * (2 - 1)) : ℝ) *
            (densityBoundLt3 2 (-1 / 50) (densityConstLt3 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁)
              (thm1_4_t0 2 (1 / 100) (-1 / 50))) ^ ((2 - 3) / 4 : ℝ)) /
          ((1 / 8 * (2 + 1)) / (2 * (2 - 1)) *
            (2 * Real.sqrt ((1 / 2 : ℝ) * 2) / (2 - 1)) ^ ((3 - 2) / (2 * (2 - 1)) : ℝ) *
            (densityBoundLt3 2 (-1 / 50) (densityConstLt3 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁)
              (thm1_4_t0 2 (1 / 100) (-1 / 50))) ^ ((3 - 2) / 4 : ℝ)) =
          (8 / 1875 : ℝ) * (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) * (d_t0 ^ (-(1 / 4 : ℝ))) ^ 2 :=
      hratio_eq
    rw [hgoal_eq]
    have hsq_le : (d_t0 ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 84 ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos hd_t0_pos _).le hd_inv_q 2
    have hmul : (1 + t₀) ^ (-2 * (-1 / 50) : ℝ) * (d_t0 ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 2 * 84 ^ 2 :=
      mul_le_mul h1t0_pow hsq_le (sq_nonneg _) (by norm_num)
    linarith
  have hN_le : thm1_4_N (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) ≤ 8 + 1 / 100 := by
    rw [thm1_4_N_apply, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num)]
    linarith
  have hE0_inv : (riccatiExp 2 (1 / 100) (-1 / 50) 0)⁻¹ ≤ 2 := by
    rw [riccatiExp_apply, add_zero, Real.one_rpow, mul_one, ← Real.exp_neg]
    exact exp_le_two_of_le_half (by norm_num)
  have hK4_le : thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) ≤ 19 := by
    rw [thm1_4_K4_apply, hkc_val, hφ4_val, Real.one_rpow, mul_one]
    have hprod : thm1_4_N (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) *
        (riccatiExp 2 (1 / 100) (-1 / 50) 0)⁻¹ ≤ (8 + 1 / 100) * 2 :=
      mul_le_mul hN_le hE0_inv (inv_pos.mpr (riccatiExp_pos _ _ _ _)).le (by norm_num)
    linarith
  have h3_pow_lt : (3 : ℝ) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) < 1 / 5 := by
    rw [show -((2 + 1) / (2 * (2 - 1)) : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), one_div, inv_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num)]
    have hsq : (5 : ℝ) ^ 2 < ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_two ((3 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (3 / 2 : ℝ)]
  have hK4_pos : 0 < thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) :=
    thm1_4_K4_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hterm1_pos :
      0 < thm1_4_K3 (1 / 2) 2 4 (1 / 100) * (phiFun (1 / 2) 2 (4 / 9)) ^ (-(2 / (2 - 1) : ℝ)) :=
    mul_pos hK3_pos (Real.rpow_pos_of_pos (by rw [hφ49_val]; norm_num) _)
  have hprod_lt : thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) *
      (phiFun (1 / 2) 2 (4 / 9)) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ)) < 19 / 5 := by
    rw [hφ49_val]
    calc thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) *
          (3 : ℝ) ^ (-((2 + 1) / (2 * (2 - 1)) : ℝ))
        < thm1_4_K4 (1 / 2) 2 (1 / 100) (-1 / 50) 4 C₁ (1 / 100) * (1 / 5) :=
          mul_lt_mul_of_pos_left h3_pow_lt hK4_pos
      _ ≤ 19 * (1 / 5) := by linarith
      _ = 19 / 5 := by ring
  have hdφ0 : deriv (fun _ : ℝ ↦ phiFun (1 / 2) 2 (4 / 9)) 0 = 0 := deriv_const 0 _
  refine ⟨fun _ ↦ 4 / 9, fun x ↦ -4 * Real.sin x, hcdτ, hcdu, hinit, ?_, ?_⟩
  · dsimp only; rw [hdu0, hdφ0, add_zero]; linarith
  · dsimp only; rw [hdu0, hdφ0, sub_zero]; linarith

private lemma abs_tanh_le_one (y : ℝ) : |Real.tanh y| ≤ 1 := by
  have h1 : 0 ≤ 1 + Real.tanh y := by
    rw [Real.one_add_tanh]
    exact div_nonneg (Real.exp_pos y).le (Real.cosh_pos y).le
  have h2 : 0 ≤ 1 - Real.tanh y := by
    rw [Real.one_sub_tanh]
    exact div_nonneg (Real.exp_pos (-y)).le (Real.cosh_pos y).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `C¹` initial-data witness `(τ₀, u₀)` with `τ₀(x) = 1` and
`u₀(x) = -C₀ tanh (B x / C₀)` inhabiting `InitOneSided K γ C₀ C₁ τ₀ u₀` together with both
compression inequalities (1.12) and (1.13) at `x₀ = 0` for arbitrary `K₃, K₄ : ℝ`, `1 < C₀`, and
`0 ≤ C₁`. -/
theorem thm1_4_oneSided_hypotheses_inhabited {C₀ C₁ : ℝ} (K γ K₃ K₄ : ℝ)
    (hC₀ : 1 < C₀) (hC₁ : 0 ≤ C₁) :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitOneSided K γ C₀ C₁ τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
        K₃ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
          K₄ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
        K₃ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
          K₄ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) := by
  have hC₀_pos : 0 < C₀ := by linarith
  set R : ℝ := K₃ * (phiFun K γ 1) ^ (-(2 / (γ - 1))) -
    K₄ * (phiFun K γ 1) ^ (-((γ + 1) / (2 * (γ - 1))))
  set B : ℝ := |R| + 1
  let u₀ : ℝ → ℝ := fun x ↦ -C₀ * Real.tanh (B * x / C₀)
  have hdu : ∀ x, deriv u₀ x = -B / Real.cosh (B * x / C₀) ^ 2 := by
    intro x
    have hlin : HasDerivAt (fun ξ : ℝ ↦ B * ξ / C₀) (B / C₀) x := by
      simpa using ((hasDerivAt_id x).const_mul B).div_const C₀
    have hcomp : HasDerivAt u₀ (-C₀ * (1 / Real.cosh (B * x / C₀) ^ 2 * (B / C₀))) x :=
      ((Real.hasDerivAt_tanh (B * x / C₀)).comp x hlin).const_mul (-C₀)
    rw [hcomp.deriv]
    field_simp [hC₀_pos.ne', (Real.cosh_pos (B * x / C₀)).ne']
  have hdφ : ∀ x, deriv (fun _ : ℝ ↦ phiFun K γ 1) x = 0 := fun x ↦ deriv_const x _
  refine ⟨fun _ ↦ 1, u₀, contDiff_const,
    contDiff_const.mul (Real.contDiff_tanh.comp ((contDiff_const.mul contDiff_id).div_const C₀)),
    { pos_C₀ := hC₀_pos
      abs_u₀_le := fun x ↦ by
        simp only [u₀, abs_mul, abs_neg, abs_of_pos hC₀_pos]
        calc C₀ * |Real.tanh (B * x / C₀)| ≤ C₀ * 1 :=
              mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hC₀_pos.le
          _ = C₀ := mul_one _
      inv_lt_τ₀ := fun _ ↦ inv_lt_one_of_one_lt₀ hC₀
      τ₀_le := fun _ ↦ hC₀.le
      w_deriv_le := fun x ↦ by
        rw [hdu x, hdφ x, add_zero]
        have hB : 0 < B := by dsimp only [B]; linarith [abs_nonneg R]
        have hnonpos : -B / Real.cosh (B * x / C₀) ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith
      z_deriv_le := fun x ↦ by
        rw [hdu x, hdφ x, sub_zero]
        have hB : 0 < B := by dsimp only [B]; linarith [abs_nonneg R]
        have hnonpos : -B / Real.cosh (B * x / C₀) ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith },
    ?_, ?_⟩
  · rw [hdu 0, hdφ 0, mul_zero, zero_div, Real.cosh_zero, one_pow, div_one, add_zero]
    linarith [neg_abs_le R]
  · rw [hdu 0, hdφ 0, mul_zero, zero_div, Real.cosh_zero, one_pow, div_one, sub_zero]
    linarith [neg_abs_le R]

/-- Joint non-vacuity of Theorem 2.3 (`\ref{thm1.4}`) under `InitOneSided`: for every valid
parameter tuple `(K, γ, α, λ, C₀, C₁)` with `1 < γ < 3`, `α ≥ 0`, `λ ≠ 1`, `1 < C₀`, and `0 ≤ C₁`,
the positive constants `(U_bd, C, K₃, K₄, T_max)` returned by `thm1_4_oneSided` admit an explicit
smooth initial-data witness `(τ₀, u₀)` satisfying `InitOneSided K γ C₀ C₁ τ₀ u₀` and both
compression inequalities (1.12) and (1.13) at `x₀ = 0`. -/
theorem thm1_4_hypotheses_inhabited {K γ α lam C₀ C₁ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1)
    (hC₀ : 1 < C₀) (hC₁ : 0 ≤ C₁) :
    ∃ U_bd > 0, ∃ C > 0, ∃ K₃ > 0, ∃ K₄ > 0, ∃ T_max > 0,
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitOneSided K γ C₀ C₁ τ₀ u₀ →
        ∀ x, ∀ t ∈ Ico 0 T,
          |u (x, t)| ≤ U_bd ∧ densityBoundLt3 γ lam C t ≤ (τ (x, t))⁻¹) ∧
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitOneSided K γ C₀ C₁ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max) ∧
      ∃ τ₀ u₀ : ℝ → ℝ,
        ContDiff ℝ 1 τ₀ ∧
        ContDiff ℝ 1 u₀ ∧
        InitOneSided K γ C₀ C₁ τ₀ u₀ ∧
        deriv u₀ 0 + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
          K₃ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
            K₄ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) ∧
        deriv u₀ 0 - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
          K₃ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
            K₄ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) := by
  obtain ⟨U_bd, hU, C, hC, K₃, hK₃, K₄, hK₄, T_max, hT, hbd, hblow⟩ :=
    thm1_4_oneSided (C₀ := C₀) (C₁ := C₁) hK hγ1 hγ3 hα hlam (by linarith)
  exact ⟨U_bd, hU, C, hC, K₃, hK₃, K₄, hK₄, T_max, hT, hbd, hblow,
    thm1_4_oneSided_hypotheses_inhabited K γ K₃ K₄ hC₀ hC₁⟩

end Papers.arxiv_2201_07957

end
