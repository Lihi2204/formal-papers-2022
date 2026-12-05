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

public import Papers.arxiv_2201_07957.RiccatiEstimatesLtThree

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Time Singularity Formation for `1 < γ < 3` and `λ ≠ 1` (Theorem 2.3)

Establishes Theorem 2.3 (`\ref{thm1.4}`) for the 1D isentropic compressible Euler equations with
time-dependent damping in the polytropic regime `1 < γ < 3` and `λ ≠ 1`: uniform velocity bounds,
positive time-dependent density lower bounds precluding finite-time vacuum, and explicit finite
lifespan upper bounds under both `InitOneSided` and `InitBound110`. In all regimes where the
quadratic Riccati coefficient has divergent integral (`λ ≥ α(γ - 1)/(γ - 3)`, and `α > 0`,
`λ < α(γ - 1)/(γ - 3)` with `α(3γ - 1)/(2(3 - γ)) + λ ≥ 0`), the explicit thresholds `thm1_4_K3`,
`thm1_4_K4`, and `thm1_4_Tmax` exploit the divergent integral `∫ c / (1 + s) = +∞` rather than
truncating at unit time, yielding sharp non-vacuous constants. Explicit `C¹` initial-data witnesses
establish joint satisfiability under `InitBound110` (in undamped, damped Case 1, and two-phase
`α > 0, λ < α(γ - 1)/(γ - 3) < 0` regimes) and universally under `InitOneSided`. All results are
proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.init110SlopeBound`, `thm1_4_t0`, `thm1_4_K3tilde`, `thm1_4_K4tilde`,
  `thm1_4_N`, `thm1_4_K3`, `thm1_4_K4`, `thm1_4_Tmax`: Explicit positive thresholds and lifespan
  bounds for Theorem 2.3 (`\ref{thm1.4}`).
- `Papers.arxiv_2201_07957.thm1_4_oneSided_explicit`, `thm1_4_explicit`, `thm1_4_oneSided`,
  `thm1_4`, `thm1_4_no_global_solution`: Uniform velocity bound, time-dependent density lower bound,
  and finite-time singularity formation for `1 < γ < 3` and `λ ≠ 1`.
- `Papers.arxiv_2201_07957.thm1_4_grad_blowup_of_riccati_atBot`: Gradient blow-up
  `|u_x| + |τ_x| → +∞` along curves where `riccatiY` or `riccatiQ` diverges to `-∞`.

(Explicit `C¹` initial-data non-vacuity witnesses under `InitBound110` and `InitOneSided` are
established in `BlowUpGammaLtThreeWitnesses.lean`.)

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorem 2.3
  (`\ref{thm1.4}`, eqs. `\eqref{1.20}`–`\eqref{1.13}`); Section 3.1 Step 5
  (`\eqref{4.26}`–`\eqref{31}`, gradient blow-up conclusion at line 1064).

## Formalization Notes
- None (uses the repaired `lem1_1_uniform_bound` and `riccatiExp` from
  `UniformBoundsAndRiccati.lean`; note `main.tex:1048` writes `K₃ = α(γ - 1)/(K_c(γ - 3)) ≤ 0`
  whereas Theorem 2.3 claims `K₃ > 0`, which `thm1_4_K3` fulfills for any `ε > 0`).
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter
open scoped Topology

/-! ### Explicit thresholds and lifespan bounds for Theorem 2.3 (`\ref{thm1.4}`) -/

/-- One-sided Riemann-invariant slope bound implied by `InitBound110 C₀`. -/
noncomputable def init110SlopeBound (K γ C₀ : ℝ) : ℝ :=
  C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀

theorem init110SlopeBound_def (K γ : ℝ) :
    init110SlopeBound K γ = fun C₀ ↦ C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀ := by rfl

@[simp]
theorem init110SlopeBound_apply (K γ C₀ : ℝ) :
    init110SlopeBound K γ C₀ = C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀ := by rfl

/-- Sign-change time `t₀ > 0` of `riccatiA0` in Case 2b (`α > 0`, `λ < α(γ - 1)/(γ - 3) < 0`). -/
noncomputable def thm1_4_t0 (γ α lam : ℝ) : ℝ :=
  (α * (γ - 1) / (lam * (γ - 3))) ^ (1 / (lam - 1)) - 1

theorem thm1_4_t0_def (γ α : ℝ) :
    thm1_4_t0 γ α = fun lam ↦ (α * (γ - 1) / (lam * (γ - 3))) ^ (1 / (lam - 1)) - 1 := by rfl

@[simp]
theorem thm1_4_t0_apply (γ α lam : ℝ) :
    thm1_4_t0 γ α lam = (α * (γ - 1) / (lam * (γ - 3))) ^ (1 / (lam - 1)) - 1 := by rfl

/-- Positivity of `thm1_4_t0` when `1 < γ < 3`, `0 < α`, and `λ < α(γ - 1)/(γ - 3)`. -/
theorem thm1_4_t0_pos {γ α lam : ℝ} (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 < α)
    (hlam : lam < α * (γ - 1) / (γ - 3)) : 0 < thm1_4_t0 γ α lam := by
  have hlam_neg : lam < 0 := lt_of_lt_of_le hlam
    (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (by linarith)) (by linarith))
  have hden_pos : 0 < lam * (γ - 3) := mul_pos_of_neg_of_neg hlam_neg (by linarith)
  set r : ℝ := α * (γ - 1) / (lam * (γ - 3))
  have hr_pos : 0 < r := div_pos (mul_pos hα (by linarith)) hden_pos
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hden_pos]
    have hmul := mul_lt_mul_of_neg_right hlam (by linarith : γ - 3 < 0)
    rwa [div_mul_cancel₀ _ (by linarith : γ - 3 ≠ 0)] at hmul
  have hinv : r ^ (1 / (lam - 1)) = (r ^ (1 / (1 - lam)))⁻¹ := by
    rw [← Real.rpow_neg hr_pos.le]
    congr 1
    have hne1 : 1 - lam ≠ 0 := by linarith
    have hne2 : lam - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hgt : 1 < r ^ (1 / (lam - 1)) := by
    rw [hinv, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos hr_pos _,
      Real.rpow_lt_one hr_pos.le hr_lt_one (div_pos one_pos (by linarith))⟩
  rw [thm1_4_t0_apply]; linarith

/-- Phase-1 upper bound `K̃₃` on `riccatiA0` on `[0, t₀]` for `1 < γ < 3` and
`λ < α(γ - 1)/(γ - 3) < 0`. -/
noncomputable def thm1_4_K3tilde (K γ α lam C₀ C₁ : ℝ) : ℝ :=
  (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
    (1 + thm1_4_t0 γ α lam) ^ (-2 * lam) *
    (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
    (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^ ((γ - 3) / 4)

theorem thm1_4_K3tilde_def (K γ α lam C₀ : ℝ) :
    thm1_4_K3tilde K γ α lam C₀ = fun C₁ ↦
      (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
        (1 + thm1_4_t0 γ α lam) ^ (-2 * lam) *
        (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^
          ((γ - 3) / 4) := by rfl

@[simp]
theorem thm1_4_K3tilde_apply (K γ α lam C₀ C₁ : ℝ) :
    thm1_4_K3tilde K γ α lam C₀ C₁ =
      (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
        (1 + thm1_4_t0 γ α lam) ^ (-2 * lam) *
        (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^
          ((γ - 3) / 4) := by rfl

/-- Phase-1 lower bound `K̃₄` on `riccatiA2` on `[0, t₀]` for `1 < γ < 3` and
`λ < α(γ - 1)/(γ - 3) < 0`. -/
noncomputable def thm1_4_K4tilde (K γ α lam C₀ C₁ : ℝ) : ℝ :=
  phiA2Const K γ *
    (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^ ((3 - γ) / 4)

theorem thm1_4_K4tilde_def (K γ α lam C₀ : ℝ) :
    thm1_4_K4tilde K γ α lam C₀ = fun C₁ ↦
      phiA2Const K γ *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^
          ((3 - γ) / 4) := by rfl

@[simp]
theorem thm1_4_K4tilde_apply (K γ α lam C₀ C₁ : ℝ) :
    thm1_4_K4tilde K γ α lam C₀ C₁ =
      phiA2Const K γ *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam)) ^
          ((3 - γ) / 4) := by rfl

/-- Explicit Riccati initial threshold `N > 0` for Theorem 2.3 (`\ref{thm1.4}`) with accuracy
margin `ε > 0`. Uses arbitrarily small `N = ε` in Case 1 (`λ ≥ α(γ - 1)/(γ - 3)`) and
`N = √(K̃₃/K̃₄) + ε` in Case 2b-i (`α(3γ - 1)/(2(3 - γ)) + λ ≥ 0`), exploiting the divergent
integral `∫ c / (1 + s) = +∞`. -/
noncomputable def thm1_4_N (K γ α lam C₀ C₁ ε : ℝ) : ℝ :=
  if α * (γ - 1) / (γ - 3) ≤ lam then ε
  else if α = 0 then
    1 / (phiA2Const K γ *
      (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) 1) ^ ((3 - γ) / 4)) + ε
  else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
    Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε
  else
    max
      (1 / (phiA2Const K γ *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam + 1)) ^
          ((3 - γ) / 4)))
      (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)) + ε

theorem thm1_4_N_def (K γ α lam C₀ C₁ : ℝ) :
    thm1_4_N K γ α lam C₀ C₁ = fun ε ↦
      if α * (γ - 1) / (γ - 3) ≤ lam then ε
      else if α = 0 then
        1 / (phiA2Const K γ *
          (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) 1) ^ ((3 - γ) / 4)) + ε
      else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
        Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε
      else
        max
          (1 / (phiA2Const K γ *
            (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam + 1)) ^
              ((3 - γ) / 4)))
          (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)) + ε := by
  rfl

@[simp]
theorem thm1_4_N_apply (K γ α lam C₀ C₁ ε : ℝ) :
    thm1_4_N K γ α lam C₀ C₁ ε =
      if α * (γ - 1) / (γ - 3) ≤ lam then ε
      else if α = 0 then
        1 / (phiA2Const K γ *
          (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) 1) ^ ((3 - γ) / 4)) + ε
      else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
        Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε
      else
        max
          (1 / (phiA2Const K γ *
            (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam + 1)) ^
              ((3 - γ) / 4)))
          (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)) + ε := by
  rfl

theorem thm1_4_N_pos {K γ α lam C₀ C₁ ε : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    0 < thm1_4_N K γ α lam C₀ C₁ ε := by
  rw [thm1_4_N_apply]
  have hC : 0 < densityConstLt3 K γ α lam C₀ C₁ := densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀
  split_ifs with h1 h2 h3
  · exact hε
  · have hpos : 0 < phiA2Const K γ *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) 1) ^ ((3 - γ) / 4) :=
      mul_pos (phiA2Const_pos hK hγ1)
        (Real.rpow_pos_of_pos (densityBoundLt3_pos hC zero_le_one) _)
    linarith [div_pos one_pos hpos]
  · linarith [Real.sqrt_nonneg (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)]
  · linarith [le_max_right
      (1 / (phiA2Const K γ *
        (densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) (thm1_4_t0 γ α lam + 1)) ^
          ((3 - γ) / 4)))
      (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)),
      Real.sqrt_nonneg (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)]

/-- Explicit positive constant `K₃ = ε * φ(C₀)^((3 - γ)/(2(γ - 1)))` for Theorem 2.3
(`\ref{thm1.4}`). -/
noncomputable def thm1_4_K3 (K γ C₀ ε : ℝ) : ℝ :=
  ε * (phiFun K γ C₀) ^ ((3 - γ) / (2 * (γ - 1)))

theorem thm1_4_K3_def (K γ C₀ : ℝ) :
    thm1_4_K3 K γ C₀ = fun ε ↦ ε * (phiFun K γ C₀) ^ ((3 - γ) / (2 * (γ - 1))) := by rfl

@[simp]
theorem thm1_4_K3_apply (K γ C₀ ε : ℝ) :
    thm1_4_K3 K γ C₀ ε = ε * (phiFun K γ C₀) ^ ((3 - γ) / (2 * (γ - 1))) := by rfl

theorem thm1_4_K3_pos {K γ C₀ ε : ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    0 < thm1_4_K3 K γ C₀ ε :=
  mul_pos hε (Real.rpow_pos_of_pos (phiFun_pos hK hγ1 hC₀) _)

/-- Explicit positive constant `K₄` for Theorem 2.3 (`\ref{thm1.4}`). -/
noncomputable def thm1_4_K4 (K γ α lam C₀ C₁ ε : ℝ) : ℝ :=
  thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹ + ε +
    (α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1)))

theorem thm1_4_K4_def (K γ α lam C₀ C₁ : ℝ) :
    thm1_4_K4 K γ α lam C₀ C₁ = fun ε ↦
      thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹ + ε +
        (α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) := by rfl

@[simp]
theorem thm1_4_K4_apply (K γ α lam C₀ C₁ ε : ℝ) :
    thm1_4_K4 K γ α lam C₀ C₁ ε =
      thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹ + ε +
        (α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) := by rfl

theorem thm1_4_K4_pos {K γ α lam C₀ C₁ ε : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    0 < thm1_4_K4 K γ α lam C₀ C₁ ε := by
  rw [thm1_4_K4_apply]
  have hN := thm1_4_N_pos (K := K) (γ := γ) (α := α) (lam := lam) (C₀ := C₀) (C₁ := C₁)
    hK hγ1 hγ3 hC₀ hε
  have h1 : 0 < thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹ :=
    mul_pos hN (inv_pos.mpr (riccatiExp_pos γ α lam 0))
  have h2 : 0 ≤ (α * (γ - 1) / (kC K γ * (3 - γ))) *
      (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) :=
    mul_nonneg (div_nonneg (mul_nonneg hα (by linarith)) (mul_pos (kC_pos hK hγ1) (by linarith)).le)
      (Real.rpow_pos_of_pos (phiFun_pos hK hγ1 hC₀) _).le
  linarith

/-- Explicit uniform lifespan upper bound `T_max > 0` for Theorem 2.3 (`\ref{thm1.4}`). -/
noncomputable def thm1_4_Tmax (K γ α lam C₀ C₁ ε : ℝ) : ℝ :=
  if α * (γ - 1) / (γ - 3) ≤ lam then
    Real.exp
      (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
        (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) * ε) + 1) - 1
  else if α = 0 then 1
  else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
    (1 + thm1_4_t0 γ α lam) *
      Real.exp
        (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
          (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε)) + 1) -
      1
  else
    thm1_4_t0 γ α lam + 1

theorem thm1_4_Tmax_def (K γ α lam C₀ C₁ : ℝ) :
    thm1_4_Tmax K γ α lam C₀ C₁ = fun ε ↦
      if α * (γ - 1) / (γ - 3) ≤ lam then
        Real.exp
          (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
            (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) * ε) + 1) - 1
      else if α = 0 then 1
      else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
        (1 + thm1_4_t0 γ α lam) *
          Real.exp
            (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
              (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε)) +
              1) - 1
      else
        thm1_4_t0 γ α lam + 1 := by rfl

@[simp]
theorem thm1_4_Tmax_apply (K γ α lam C₀ C₁ ε : ℝ) :
    thm1_4_Tmax K γ α lam C₀ C₁ ε =
      if α * (γ - 1) / (γ - 3) ≤ lam then
        Real.exp
          (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
            (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) * ε) + 1) - 1
      else if α = 0 then 1
      else if 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam then
        (1 + thm1_4_t0 γ α lam) *
          Real.exp
            (1 / (phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
              (Real.sqrt (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε)) +
              1) - 1
      else
        thm1_4_t0 γ α lam + 1 := by rfl

theorem thm1_4_Tmax_pos {K γ α lam C₀ C₁ ε : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    0 < thm1_4_Tmax K γ α lam C₀ C₁ ε := by
  rw [thm1_4_Tmax_apply]
  have hC : 0 < densityConstLt3 K γ α lam C₀ C₁ := densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀
  by_cases h1 : α * (γ - 1) / (γ - 3) ≤ lam
  · rw [ite_eq_left h1]
    have hE : 0 < (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) := by
      split_ifs
      · exact inv_pos.mpr (riccatiExp_pos γ α lam 0)
      · exact one_pos
    have hden : 0 < phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
        (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) * ε :=
      mul_pos (mul_pos (mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)) hE) hε
    have hgt1 : 1 < Real.exp (1 / (phiA2Const K γ *
        (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
        (if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1) * ε) + 1) :=
      Real.one_lt_exp_iff.mpr (by linarith [div_pos one_pos hden])
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : α = 0
    · rw [ite_eq_left h2]; exact one_pos
    · rw [ite_eq_right h2]
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm h2)
      have ht₀_pos : 0 < thm1_4_t0 γ α lam := thm1_4_t0_pos hγ1 hγ3 hα_pos (not_le.mp h1)
      by_cases h3 : 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam
      · rw [ite_eq_left h3]
        have hN : 0 < Real.sqrt
            (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε := by
          linarith [Real.sqrt_nonneg
            (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁)]
        have hden : 0 < phiA2Const K γ * (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
            (Real.sqrt
              (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε) :=
          mul_pos (mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)) hN
        have hexp_gt1 : 1 < Real.exp (1 / (phiA2Const K γ *
            (densityConstLt3 K γ α lam C₀ C₁) ^ ((3 - γ) / 4) *
            (Real.sqrt
              (thm1_4_K3tilde K γ α lam C₀ C₁ / thm1_4_K4tilde K γ α lam C₀ C₁) + ε)) + 1) :=
          Real.one_lt_exp_iff.mpr (by linarith [div_pos one_pos hden])
        nlinarith
      · rw [ite_eq_right h3]; linarith

/-! ### Theorem 2.3 (`\ref{thm1.4}`, `1 < γ < 3` and `λ ≠ 1`) -/

/-- Bridges the explicit initial condition with `thm1_4_K3` and `thm1_4_K4` to `Y₀ < -N` for
`1 < γ < 3` and `λ ≠ 1`, using `phiFun K γ C₀ ≤ φ₀` (implied by `τ₀(x₀) ≤ C₀`). -/
private lemma riccati_init_lt_neg_N_explicit {K γ α lam C₀ C₁ ε φ₀ D : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hφ₀_ge : phiFun K γ C₀ ≤ φ₀)
    (hD : D < thm1_4_K3 K γ C₀ ε * φ₀ ^ (-(2 / (γ - 1))) -
      thm1_4_K4 K γ α lam C₀ C₁ ε * φ₀ ^ (-((γ + 1) / (2 * (γ - 1))))) :
    (φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D -
      (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1)))) *
      riccatiExp γ α lam 0 < -thm1_4_N K γ α lam C₀ C₁ ε := by
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  have hφmin : 0 < phiFun K γ C₀ := phiFun_pos hK hγ1 hC₀
  have hφ₀ : 0 < φ₀ := lt_of_lt_of_le hφmin hφ₀_ge
  have hkc : 0 < kC K γ := kC_pos hK hγ1
  set K₃ : ℝ := thm1_4_K3 K γ C₀ ε
  set K₄ : ℝ := thm1_4_K4 K γ α lam C₀ C₁ ε
  have hexp1 : (γ + 1) / (2 * (γ - 1)) + -(2 / (γ - 1)) = (γ - 3) / (2 * (γ - 1)) := by
    field_simp [hγ1_ne]; ring
  have hexp2 : (γ + 1) / (2 * (γ - 1)) + -((γ + 1) / (2 * (γ - 1))) = 0 := by ring
  have hmul := mul_lt_mul_of_pos_left hD (Real.rpow_pos_of_pos hφ₀ ((γ + 1) / (2 * (γ - 1))))
  have hrhs : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) *
      (K₃ * φ₀ ^ (-(2 / (γ - 1))) - K₄ * φ₀ ^ (-((γ + 1) / (2 * (γ - 1))))) =
      K₃ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) - K₄ := by
    rw [mul_sub,
      show φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * (K₃ * φ₀ ^ (-(2 / (γ - 1)))) =
        K₃ * (φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * φ₀ ^ (-(2 / (γ - 1)))) by ring,
      ← Real.rpow_add hφ₀, hexp1,
      show φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * (K₄ * φ₀ ^ (-((γ + 1) / (2 * (γ - 1))))) =
        K₄ * (φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * φ₀ ^ (-((γ + 1) / (2 * (γ - 1))))) by ring,
      ← Real.rpow_add hφ₀, hexp2, Real.rpow_zero, mul_one]
  have hterm_eq : -((α * (γ - 1)) / (kC K γ * (γ - 3))) =
      α * (γ - 1) / (kC K γ * (3 - γ)) := by
    have h1 : γ - 3 ≠ 0 := by linarith
    have h2 : 3 - γ ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hφpow_le : φ₀ ^ ((γ - 3) / (2 * (γ - 1))) ≤
      (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) :=
    Real.rpow_le_rpow_of_nonpos hφmin hφ₀_ge
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hK3_prod : K₃ * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) = ε := by
    dsimp only [K₃]
    rw [thm1_4_K3_apply, mul_assoc, ← Real.rpow_add hφmin,
      show (3 - γ) / (2 * (γ - 1)) + (γ - 3) / (2 * (γ - 1)) = 0 by ring,
      Real.rpow_zero, mul_one]
  have hK3_le : K₃ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) ≤ ε := by
    rw [← hK3_prod]
    exact mul_le_mul_of_nonneg_left hφpow_le (thm1_4_K3_pos hK hγ1 hC₀ hε).le
  have hα_le : (α * (γ - 1) / (kC K γ * (3 - γ))) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) ≤
      (α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) :=
    mul_le_mul_of_nonneg_left hφpow_le
      (div_nonneg (mul_nonneg hα (by linarith)) (mul_pos hkc (by linarith)).le)
  have hbracket : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D -
      (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) <
      -(thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹) := by
    have hsub_eq : K₃ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) -
        (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) =
        K₃ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) +
          (α * (γ - 1) / (kC K γ * (3 - γ))) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) := by
      rw [sub_eq_add_neg, ← neg_mul, hterm_eq]
    have hK4_eq : K₄ = thm1_4_N K γ α lam C₀ C₁ ε * (riccatiExp γ α lam 0)⁻¹ + ε +
        (α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ C₀) ^ ((γ - 3) / (2 * (γ - 1))) :=
      thm1_4_K4_apply K γ α lam C₀ C₁ ε
    linarith
  have hE0 := riccatiExp_pos γ α lam 0
  have hfinal := mul_lt_mul_of_pos_right hbracket hE0
  simpa only [neg_mul, mul_assoc, inv_mul_cancel₀ hE0.ne', mul_one] using hfinal

/-- Extracts the characteristic Riccati trajectory from an explicit initial compression inequality
under `InitOneSided` for `1 < γ < 3` and `λ ≠ 1`. -/
private lemma exists_riccati_char_lt_three_explicit {K γ α lam T t₁ C₀ C₁ ε : ℝ}
    {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1)
    (hC₀ : 0 < C₀) (hε : 0 < ε)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀) (ht₁ : t₁ ∈ Ico 0 T)
    (hdata : ∃ x₀,
      px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
        thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
          thm1_4_K4 K γ α lam C₀ C₁ ε * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
      px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
        thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
          thm1_4_K4 K γ α lam C₀ C₁ ε * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) :
    ∃ Y γ_c : ℝ → ℝ,
      Y 0 < -thm1_4_N K γ α lam C₀ C₁ ε ∧
      ContinuousOn Y (Icc 0 t₁) ∧
      (∀ t ∈ Icc 0 t₁,
        HasDerivWithinAt Y
          (riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
            riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2)
          (Icc 0 t₁) t) := by
  have hγ3_ne : γ ≠ 3 := by linarith
  obtain ⟨x₀, hx₀⟩ := hdata
  have h0_ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.pos_T⟩
  have h0_icc : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.mpr ht₁.1
  have hτ₀_pos : 0 < τ (x₀, 0) := h.pos_τ x₀ 0 h0_ico
  have hτ₀_le : τ (x₀, 0) ≤ C₀ := h.init_τ x₀ ▸ hinit.τ₀_le x₀
  have hφ₀_ge : phiFun K γ C₀ ≤ phiFun K γ (τ (x₀, 0)) := by
    rw [phiFun_apply, phiFun_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ₀_pos hτ₀_le (by linarith))
      (div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (by linarith))
  rcases hx₀ with hw | hz
  · obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_fwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hY_d := lem1_2_fwd hK hγ1 hγ3_ne hlam h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiY K γ α lam τ u (γ_f s) s, γ_f, ?_,
      fun t ht ↦ (hY_d t ht).continuousWithinAt, hY_d⟩
    dsimp only; rw [hγ0, riccatiY_apply, h.px_riemannW h0_ico]
    simpa only [add_zero, Real.one_rpow, mul_one] using
      riccati_init_lt_neg_N_explicit (C₁ := C₁) hK hγ1 hγ3 hα hC₀ hε hφ₀_ge hw
  · obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_bwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hQ_d := lem1_2_bwd hK hγ1 hγ3_ne hlam h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiQ K γ α lam τ u (γ_b s) s, γ_b, ?_,
      fun t ht ↦ (hQ_d t ht).continuousWithinAt, hQ_d⟩
    dsimp only; rw [hγ0, riccatiQ_apply, h.px_riemannZ h0_ico]
    simpa only [add_zero, Real.one_rpow, mul_one] using
      riccati_init_lt_neg_N_explicit (C₁ := C₁) hK hγ1 hγ3 hα hC₀ hε hφ₀_ge hz

/-- Core explicit-constant finite-time blow-up for Theorem 2.3 (`\ref{thm1.4}`) under
`InitOneSided`: for any `ε > 0`, any classical `C¹` Euler solution satisfying the compression
inequality with `thm1_4_K3` and `thm1_4_K4` has lifespan `T ≤ thm1_4_Tmax`. -/
private lemma thm1_4_blowup_explicit {K γ α lam T C₀ C₁ ε : ℝ}
    {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1)
    (hC₀ : 0 < C₀) (hε : 0 < ε)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀)
    (hdata : ∃ x₀,
      px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
        thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
          thm1_4_K4 K γ α lam C₀ C₁ ε * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
      px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
        thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
          thm1_4_K4 K γ α lam C₀ C₁ ε * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) :
    T ≤ thm1_4_Tmax K γ α lam C₀ C₁ ε := by
  set C : ℝ := densityConstLt3 K γ α lam C₀ C₁
  have hC : 0 < C := densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀
  have hdens := density_lower_bound_lt_three_oneSided_explicit hK hγ1 hγ3 hα hC₀ h hinit
  by_contra hT; push Not at hT
  have hTmax_pos : 0 < thm1_4_Tmax K γ α lam C₀ C₁ ε := thm1_4_Tmax_pos hK hγ1 hγ3 hα hC₀ hε
  obtain ⟨Y, γ_c, hY0, hY_cont, hY_d⟩ := exists_riccati_char_lt_three_explicit
    hK hγ1 hγ3 hα hlam hC₀ hε h hinit ⟨hTmax_pos.le, hT⟩ hdata
  rcases le_or_gt (α * (γ - 1) / (γ - 3)) lam with hlam_ge | hlam_lt
  · -- Case 1: `λ ≥ α(γ - 1)/(γ - 3)` and `λ ≠ 1`, exploiting `∫_0^∞ c_min / (1 + s) = +∞`.
    set E_min : ℝ := if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1
    have hE_min_pos : 0 < E_min := by
      dsimp only [E_min]; split_ifs
      · exact inv_pos.mpr (riccatiExp_pos γ α lam 0)
      · exact one_pos
    set c_min : ℝ := phiA2Const K γ * C ^ ((3 - γ) / 4) * E_min
    have hc_min : 0 < c_min :=
      mul_pos (mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)) hE_min_pos
    have hN_eq : thm1_4_N K γ α lam C₀ C₁ ε = ε := by rw [thm1_4_N_apply, ite_eq_left hlam_ge]
    have hTmax_eq : thm1_4_Tmax K γ α lam C₀ C₁ ε = Real.exp (1 / (c_min * ε) + 1) - 1 := by
      rw [thm1_4_Tmax_apply, ite_eq_left hlam_ge]
    rw [hN_eq] at hY0
    set T_max : ℝ := thm1_4_Tmax K γ α lam C₀ C₁ ε
    have ha_cont : ContinuousOn (fun s : ℝ ↦ c_min / (1 + s)) (Icc 0 T_max) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun s hs ↦ by linarith [hs.1]
    have ha_nn : ∀ s ∈ Icc 0 T_max, 0 ≤ c_min / (1 + s) := fun s hs ↦
      div_nonneg hc_min.le (by linarith [hs.1])
    have hineq : ∀ t ∈ Ioo 0 T_max,
        riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
          riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
          -(c_min / (1 + t)) * (Y t) ^ 2 := by
      intro t ht
      have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
      have ha0 := riccatiA0_nonpos_of_lam_ge (K := K) hK hγ1 hγ3 hα hlam_ge ht.1.le
        (phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht_ico))
      have ha2 : c_min / (1 + t) ≤ riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t :=
        riccatiA2_ge_div_one_add (K := K) hK hγ1 hγ3 hα hlam_ge hlam hC
          (h.pos_τ (γ_c t) t ht_ico) ht.1.le (hdens (γ_c t) t ht_ico)
      have hmul := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (Y t))
      linarith
    have hint : -1 / Y 0 < ∫ s in (0 : ℝ)..T_max, c_min / (1 + s) := by
      rw [integral_const_div_one_add_Icc le_rfl hTmax_pos.le, add_zero, div_one,
        show 1 + T_max = Real.exp (1 / (c_min * ε) + 1) by rw [hTmax_eq]; ring,
        Real.log_exp]
      have hY0_neg : Y 0 < 0 := hY0.trans (neg_lt_zero.mpr hε)
      have h1' : -1 / Y 0 < 1 / ε := by
        rw [show (-1 : ℝ) / Y 0 = 1 / (-Y 0) by field_simp [hY0_neg.ne]]
        exact one_div_lt_one_div_of_lt hε (by linarith)
      have h2 : c_min * (1 / (c_min * ε) + 1) = 1 / ε + c_min := by
        field_simp [hc_min.ne', hε.ne']
      linarith
    exact riccati_var_coeff_pure_blowup hTmax_pos hY_cont hY_d ha_cont ha_nn hineq
      (hY0.trans (neg_lt_zero.mpr hε)) hint
  · -- Case 2: `λ < α(γ - 1)/(γ - 3) ≤ 0`.
    have hnot1 : ¬ (α * (γ - 1) / (γ - 3) ≤ lam) := not_le.mpr hlam_lt
    have hlam_neg : lam < 0 := lt_of_lt_of_le hlam_lt
      (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) (by linarith))
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · -- Case 2a: `α = 0` and `λ < 0`.
      set c₁ : ℝ := phiA2Const K γ * (densityBoundLt3 γ lam C 1) ^ ((3 - γ) / 4)
      have hc₁ : 0 < c₁ := mul_pos (phiA2Const_pos hK hγ1)
        (Real.rpow_pos_of_pos (densityBoundLt3_pos hC zero_le_one) _)
      have hN_eq : thm1_4_N K γ 0 lam C₀ C₁ ε = 1 / c₁ + ε := by
        rw [thm1_4_N_apply, ite_eq_right hnot1, ite_eq_left rfl]
      have hTmax_eq : thm1_4_Tmax K γ 0 lam C₀ C₁ ε = 1 := by
        rw [thm1_4_Tmax_apply, ite_eq_right hnot1, ite_eq_left rfl]
      rw [hN_eq] at hY0
      rw [hTmax_eq] at hY_cont hY_d hT
      have hineq : ∀ t ∈ Ioo 0 1,
          riccatiA0 K γ 0 lam (phiFun K γ (τ (γ_c t, t))) t -
            riccatiA2 K γ 0 lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
            -c₁ * (Y t) ^ 2 := by
        intro t ht
        have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
        have ha0 : riccatiA0 K γ 0 lam (phiFun K γ (τ (γ_c t, t))) t = 0 := by
          rw [riccatiA0_apply]; simp
        have ha2 : c₁ ≤ riccatiA2 K γ 0 lam (phiFun K γ (τ (γ_c t, t))) t :=
          riccatiA2_ge_on_Icc_lt_three_neg hK hγ1 hγ3 le_rfl hlam_neg hC zero_le_one
            (Ioo_subset_Icc_self ht) (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
        nlinarith [sq_nonneg (Y t)]
      have hY0' : Y 0 < -1 / (c₁ * 1) := by rw [mul_one, neg_div]; linarith
      exact pure_riccati_blowup_contradiction one_pos hc₁ hY_cont hY_d hineq hY0'
    · -- Case 2b: `0 < α` and `λ < α(γ - 1)/(γ - 3) < 0` (two-phase blow-up across `t₀ > 0`).
      have hα_ne : α ≠ 0 := hα_pos.ne'
      set r : ℝ := α * (γ - 1) / (lam * (γ - 3))
      have hden_pos : 0 < lam * (γ - 3) := mul_pos_of_neg_of_neg hlam_neg (by linarith)
      have hr_pos : 0 < r := div_pos (mul_pos hα_pos (by linarith)) hden_pos
      set t₀ : ℝ := thm1_4_t0 γ α lam
      have ht₀_pos : 0 < t₀ := thm1_4_t0_pos hγ1 hγ3 hα_pos hlam_lt
      have ht₀_eq : (1 + t₀) ^ (lam - 1) = r := by
        rw [show 1 + t₀ = r ^ (1 / (lam - 1)) by dsimp only [t₀, r]; rw [thm1_4_t0_apply]; ring,
          ← Real.rpow_mul hr_pos.le, one_div_mul_cancel (by linarith : lam - 1 ≠ 0), Real.rpow_one]
      set K3tilde : ℝ := thm1_4_K3tilde K γ α lam C₀ C₁
      have hK3tilde : 0 ≤ K3tilde := by
        dsimp only [K3tilde]; rw [thm1_4_K3tilde_apply]
        have h1 : 0 ≤ lam * α * (γ - 1) * (γ - 3) := by
          have ha1 : 0 ≤ lam * (γ - 3) := hden_pos.le
          have ha2 : 0 ≤ α * (γ - 1) := mul_nonneg hα_pos.le (by linarith)
          linarith [mul_nonneg ha1 ha2]
        have h2 : 0 < kC K γ * (γ - 3) ^ 2 :=
          mul_pos (kC_pos hK hγ1) (sq_pos_of_ne_zero (by linarith))
        have h3 : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
          div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
        exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg h1 h2.le)
          (Real.rpow_nonneg (by linarith) _)) (Real.rpow_pos_of_pos h3 _).le)
          (Real.rpow_pos_of_pos (densityBoundLt3_pos hC ht₀_pos.le) _).le
      set K4tilde : ℝ := thm1_4_K4tilde K γ α lam C₀ C₁
      have hK4tilde : 0 < K4tilde := by
        dsimp only [K4tilde]; rw [thm1_4_K4tilde_apply]
        exact mul_pos (phiA2Const_pos hK hγ1)
          (Real.rpow_pos_of_pos (densityBoundLt3_pos hC ht₀_pos.le) _)
      have ha0_after : ∀ {t : ℝ}, t₀ < t → t < T →
          riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t ≤ 0 := by
        intro t hgt hltT
        have ht0 : 0 ≤ t := ht₀_pos.le.trans hgt.le
        have ht_ico : t ∈ Ico 0 T := ⟨ht0, hltT⟩
        refine riccatiA0_nonpos_lt_three hK hγ1 hγ3 ht0
          (phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht_ico)) ?_
        have hrpow : (1 + t) ^ (lam - 1) ≤ r := by
          rw [← ht₀_eq]
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
        have hprod_nn : 0 ≤ lam * α * (γ - 1) * (γ - 3) := by
          have ha1 : 0 ≤ lam * (γ - 3) := hden_pos.le
          have ha2 : 0 ≤ α * (γ - 1) := mul_nonneg hα_pos.le (by linarith)
          linarith [mul_nonneg ha1 ha2]
        have hmul := mul_le_mul_of_nonneg_left hrpow hprod_nn
        have heq : lam * α * (γ - 1) * (γ - 3) * r = α ^ 2 * (γ - 1) ^ 2 := by
          dsimp only [r]; field_simp [hlam_neg.ne, (by linarith : γ - 3 ≠ 0)]
        linarith
      by_cases hmu : 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam
      · -- Case 2b-i: `α(3γ - 1)/(2(3 - γ)) + λ ≥ 0`, exploiting `∫_{t₀}^∞ c₂ / (1 + s) = +∞`.
        set N : ℝ := Real.sqrt (K3tilde / K4tilde) + ε
        have hN : 0 < N := by linarith [Real.sqrt_nonneg (K3tilde / K4tilde)]
        set c₂ : ℝ := phiA2Const K γ * C ^ ((3 - γ) / 4)
        have hc₂ : 0 < c₂ := mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)
        have hN_eq : thm1_4_N K γ α lam C₀ C₁ ε = N := by
          rw [thm1_4_N_apply, ite_eq_right hnot1, ite_eq_right hα_ne, ite_eq_left hmu]
        have hTmax_eq : thm1_4_Tmax K γ α lam C₀ C₁ ε =
            (1 + t₀) * Real.exp (1 / (c₂ * N) + 1) - 1 := by
          rw [thm1_4_Tmax_apply, ite_eq_right hnot1, ite_eq_right hα_ne, ite_eq_left hmu]
        rw [hN_eq] at hY0
        set T_max : ℝ := thm1_4_Tmax K γ α lam C₀ C₁ ε
        have ht₀_lt_Tmax : t₀ < T_max := by
          have hexp_gt1 : 1 < Real.exp (1 / (c₂ * N) + 1) :=
            Real.one_lt_exp_iff.mpr (by linarith [div_pos one_pos (mul_pos hc₂ hN)])
          rw [hTmax_eq]; nlinarith
        have hphase1 : ∀ t ∈ Ioo 0 t₀,
            riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
              riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
              -K4tilde * (Y t) ^ 2 + K3tilde := by
          intro t ht
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, (ht.2.trans ht₀_lt_Tmax).trans hT⟩
          have ha0 := riccatiA0_le_on_Icc_lt_three hK hγ1 hγ3 hα hlam_neg hC ht₀_pos.le
            (Ioo_subset_Icc_self ht) (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
          have ha2 := riccatiA2_ge_on_Icc_lt_three_neg hK hγ1 hγ3 hα hlam_neg hC ht₀_pos.le
            (Ioo_subset_Icc_self ht) (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
          have hK3_eq : (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
              (1 + t₀) ^ (-2 * lam) *
              (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
              (densityBoundLt3 γ lam C t₀) ^ ((γ - 3) / 4) = K3tilde := by
            dsimp only [K3tilde, t₀, C]; rw [thm1_4_K3tilde_apply]
          have hK4_eq : phiA2Const K γ * (densityBoundLt3 γ lam C t₀) ^ ((3 - γ) / 4) = K4tilde :=
            by dsimp only [K4tilde, t₀, C]; rw [thm1_4_K4tilde_apply]
          nlinarith [sq_nonneg (Y t)]
        have hphase2 : ∀ t ∈ Ioo t₀ T_max,
            riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
              riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
              -(c₂ / (1 + t)) * (Y t) ^ 2 := by
          intro t ht
          have ht0 : 0 ≤ t := ht₀_pos.le.trans ht.1.le
          have ht_ico : t ∈ Ico 0 T := ⟨ht0, ht.2.trans hT⟩
          have ha0 := ha0_after ht.1 (ht.2.trans hT)
          have ha2 := riccatiA2_ge_div_one_add_of_mu_nonneg hK hγ1 hγ3 hlam_neg hmu hC
            (h.pos_τ (γ_c t) t ht_ico) ht0 (hdens (γ_c t) t ht_ico)
          have hmul := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (Y t))
          linarith
        have ha_cont : ContinuousOn (fun s : ℝ ↦ c₂ / (1 + s)) (Icc t₀ T_max) :=
          continuousOn_const.div (continuousOn_const.add continuousOn_id)
            fun s hs ↦ by linarith [hs.1]
        have ha_nn : ∀ s ∈ Icc t₀ T_max, 0 ≤ c₂ / (1 + s) := fun s hs ↦
          div_nonneg hc₂.le (by linarith [hs.1])
        have hint : 1 / N < ∫ s in t₀..T_max, c₂ / (1 + s) := by
          rw [integral_const_div_one_add_Icc ht₀_pos.le ht₀_lt_Tmax.le]
          have hratio : (1 + T_max) / (1 + t₀) = Real.exp (1 / (c₂ * N) + 1) := by
            have h1t0 : (1 : ℝ) + t₀ ≠ 0 := by linarith
            rw [hTmax_eq]
            field_simp [h1t0]; ring
          rw [hratio, Real.log_exp]
          have h1 : c₂ * (1 / (c₂ * N) + 1) = 1 / N + c₂ := by field_simp [hc₂.ne', hN.ne']
          linarith
        exact riccati_two_phase_blowup ht₀_pos.le ht₀_lt_Tmax hK4tilde hK3tilde
          hY_cont hY_d hphase1 ha_cont ha_nn hphase2 hN (by dsimp only [N]; linarith) hint hY0
      · -- Case 2b-ii: `α(3γ - 1)/(2(3 - γ)) + λ < 0`.
        set t₁ : ℝ := t₀ + 1
        set c_after : ℝ := phiA2Const K γ * (densityBoundLt3 γ lam C t₁) ^ ((3 - γ) / 4)
        have hc_after : 0 < c_after :=
          mul_pos (phiA2Const_pos hK hγ1)
            (Real.rpow_pos_of_pos (densityBoundLt3_pos hC (by linarith)) _)
        set N : ℝ := max (1 / c_after) (Real.sqrt (K3tilde / K4tilde)) + ε
        have hN : 0 < N := by
          linarith [le_max_left (1 / c_after) (Real.sqrt (K3tilde / K4tilde)),
            div_pos one_pos hc_after]
        have hN_eq : thm1_4_N K γ α lam C₀ C₁ ε = N := by
          rw [thm1_4_N_apply, ite_eq_right hnot1, ite_eq_right hα_ne, ite_eq_right hmu]
        have hTmax_eq : thm1_4_Tmax K γ α lam C₀ C₁ ε = t₁ := by
          rw [thm1_4_Tmax_apply, ite_eq_right hnot1, ite_eq_right hα_ne, ite_eq_right hmu]
        rw [hN_eq] at hY0
        rw [hTmax_eq] at hY_cont hY_d hT
        have hphase1 : ∀ t ∈ Ioo 0 t₀,
            riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
              riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
              -K4tilde * (Y t) ^ 2 + K3tilde := by
          intro t ht
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, by linarith [ht.2]⟩
          have ha0 := riccatiA0_le_on_Icc_lt_three hK hγ1 hγ3 hα hlam_neg hC ht₀_pos.le
            (Ioo_subset_Icc_self ht) (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
          have ha2 := riccatiA2_ge_on_Icc_lt_three_neg hK hγ1 hγ3 hα hlam_neg hC ht₀_pos.le
            (Ioo_subset_Icc_self ht) (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
          have hK3_eq : (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
              (1 + t₀) ^ (-2 * lam) *
              (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
              (densityBoundLt3 γ lam C t₀) ^ ((γ - 3) / 4) = K3tilde := by
            dsimp only [K3tilde, t₀, C]; rw [thm1_4_K3tilde_apply]
          have hK4_eq : phiA2Const K γ * (densityBoundLt3 γ lam C t₀) ^ ((3 - γ) / 4) = K4tilde :=
            by dsimp only [K4tilde, t₀, C]; rw [thm1_4_K4tilde_apply]
          nlinarith [sq_nonneg (Y t)]
        have hphase2 : ∀ t ∈ Ioo t₀ t₁,
            riccatiA0 K γ α lam (phiFun K γ (τ (γ_c t, t))) t -
              riccatiA2 K γ α lam (phiFun K γ (τ (γ_c t, t))) t * (Y t) ^ 2 ≤
              -c_after * (Y t) ^ 2 := by
          intro t ht
          have ht0 : 0 ≤ t := ht₀_pos.le.trans ht.1.le
          have ht_ico : t ∈ Ico 0 T := ⟨ht0, ht.2.trans hT⟩
          have ha0 := ha0_after ht.1 (ht.2.trans hT)
          have ha2 := riccatiA2_ge_on_Icc_lt_three_neg hK hγ1 hγ3 hα hlam_neg hC (by linarith)
            ⟨ht0, ht.2.le⟩ (h.pos_τ (γ_c t) t ht_ico) (hdens (γ_c t) t ht_ico)
          nlinarith [sq_nonneg (Y t)]
        have hint : 1 / N < ∫ _ in t₀..t₁, c_after := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show t₁ - t₀ = 1 by dsimp only [t₁]; ring, one_mul, div_lt_iff₀ hN]
          have hle : 1 / c_after < N := by
            linarith [le_max_left (1 / c_after) (Real.sqrt (K3tilde / K4tilde))]
          have h1 := (div_lt_iff₀ hc_after).mp hle
          linarith
        exact riccati_two_phase_blowup ht₀_pos.le (by linarith : t₀ < t₁) hK4tilde hK3tilde
          hY_cont hY_d hphase1 continuousOn_const (fun _ _ ↦ hc_after.le) hphase2
          hN (by linarith [le_max_right (1 / c_after) (Real.sqrt (K3tilde / K4tilde))]) hint hY0

/-- Explicit-threshold Theorem 2.3 (`\ref{thm1.4}`) under one-sided rarefaction bounds
(`InitOneSided`): exposes the exact constants `repairedC0Tilde`, `densityConstLt3`, `thm1_4_K3`,
`thm1_4_K4`, and `thm1_4_Tmax` for every accuracy margin `ε > 0`. -/
theorem thm1_4_oneSided_explicit {K γ α lam C₀ C₁ ε : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1)
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitOneSided K γ C₀ C₁ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T,
        |u (x, t)| ≤ repairedC0Tilde K γ C₀ ∧
        densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) t ≤ (τ (x, t))⁻¹) ∧
    (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitOneSided K γ C₀ C₁ τ₀ u₀ →
      (∃ x₀,
        px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            thm1_4_K4 K γ α lam C₀ C₁ ε *
              (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
        px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            thm1_4_K4 K γ α lam C₀ C₁ ε *
              (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
      T ≤ thm1_4_Tmax K γ α lam C₀ C₁ ε) := by
  refine ⟨fun {T τ₀ u₀ τ u} h hinit x t ht ↦ ?_,
    fun {T τ₀ u₀ τ u} h hinit hdata ↦
      thm1_4_blowup_explicit hK hγ1 hγ3 hα hlam hC₀ hε h hinit hdata⟩
  exact ⟨((lem1_1_uniform_bound hK hγ1 hα h hinit.toInitBound17 le_rfl).2 x t ht).1,
    density_lower_bound_lt_three_oneSided_explicit hK hγ1 hγ3 hα hC₀ h hinit x t ht⟩

/-- Explicit-threshold Theorem 2.3 (`\ref{thm1.4}`) under `InitBound110`: exposes the exact
non-vacuous constants `repairedC0Tilde`, `densityConstLt3`, `thm1_4_K3`, `thm1_4_K4`, and
`thm1_4_Tmax` with `C₁ = init110SlopeBound K γ C₀` for every accuracy margin `ε > 0`. -/
theorem thm1_4_explicit {K γ α lam C₀ ε : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1)
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T,
        |u (x, t)| ≤ repairedC0Tilde K γ C₀ ∧
        densityBoundLt3 γ lam
          (densityConstLt3 K γ α lam C₀ (init110SlopeBound K γ C₀)) t ≤ (τ (x, t))⁻¹) ∧
    (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      (∃ x₀,
        px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            thm1_4_K4 K γ α lam C₀ (init110SlopeBound K γ C₀) ε *
              (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
        px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          thm1_4_K3 K γ C₀ ε * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            thm1_4_K4 K γ α lam C₀ (init110SlopeBound K γ C₀) ε *
              (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
      T ≤ thm1_4_Tmax K γ α lam C₀ (init110SlopeBound K γ C₀) ε) := by
  obtain ⟨hbd, hblow⟩ := thm1_4_oneSided_explicit (C₁ := init110SlopeBound K γ C₀)
    hK hγ1 hγ3 hα hlam hC₀ hε
  exact ⟨fun h hinit ↦ hbd h (hinit.toInitOneSided hK hγ1 h.contDiff_τ₀),
    fun h hinit ↦ hblow h (hinit.toInitOneSided hK hγ1 h.contDiff_τ₀)⟩

/-- Theorem 2.3 (`\ref{thm1.4}`) under one-sided rarefaction bounds (`InitOneSided`): for
`1 < γ < 3` and `λ ≠ 1`, every classical `C¹` Euler solution enjoys uniform velocity bounds, a
positive time-dependent density lower bound `densityBoundLt3 γ lam C t ≤ τ(x, t)⁻¹` (precluding
finite-time vacuum), and a uniform finite lifespan bound `T ≤ T_max` whenever the initial
compression satisfies (1.12) or (1.13). -/
theorem thm1_4_oneSided {K γ α lam C₀ C₁ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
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
        T ≤ T_max) := by
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨hbd, hblow⟩ := thm1_4_oneSided_explicit (C₁ := C₁) hK hγ1 hγ3 hα hlam hC₀ hε
  exact ⟨repairedC0Tilde K γ C₀, repairedC0Tilde_pos hK hγ1 hC₀,
    densityConstLt3 K γ α lam C₀ C₁, densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀,
    thm1_4_K3 K γ C₀ (1 / 100), thm1_4_K3_pos hK hγ1 hC₀ hε,
    thm1_4_K4 K γ α lam C₀ C₁ (1 / 100), thm1_4_K4_pos hK hγ1 hγ3 hα hC₀ hε,
    thm1_4_Tmax K γ α lam C₀ C₁ (1 / 100), thm1_4_Tmax_pos hK hγ1 hγ3 hα hC₀ hε,
    hbd, hblow⟩

/-- Theorem 2.3 (`\ref{thm1.4}`, singularity formation for `1 < γ < 3` and `λ ≠ 1`): under
initial-data bound (1.10), there exist positive constants `U_bd, C, K₃, K₄, T_max` depending only
on `(K, γ, α, λ, C₀)` (explicitly given by `thm1_4_explicit` with `ε = 1 / 100`) such that every
classical `C¹` Euler solution satisfies `|u(x, t)| ≤ U_bd` and the time-dependent density lower
bound (1.20) for all `t ∈ [0, T)`, and if in addition (1.12) or (1.13) holds at some point `x₀`,
then `T ≤ T_max`. -/
theorem thm1_4 {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
    ∃ U_bd > 0, ∃ C > 0, ∃ K₃ > 0, ∃ K₄ > 0, ∃ T_max > 0,
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        ∀ x, ∀ t ∈ Ico 0 T,
          |u (x, t)| ≤ U_bd ∧ densityBoundLt3 γ lam C t ≤ (τ (x, t))⁻¹) ∧
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max) := by
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨hbd, hblow⟩ := thm1_4_explicit (K := K) (γ := γ) (α := α) (lam := lam) (C₀ := C₀)
    hK hγ1 hγ3 hα hlam hC₀ hε
  set C₁ : ℝ := init110SlopeBound K γ C₀
  exact ⟨repairedC0Tilde K γ C₀, repairedC0Tilde_pos hK hγ1 hC₀,
    densityConstLt3 K γ α lam C₀ C₁, densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀,
    thm1_4_K3 K γ C₀ (1 / 100), thm1_4_K3_pos hK hγ1 hC₀ hε,
    thm1_4_K4 K γ α lam C₀ C₁ (1 / 100), thm1_4_K4_pos hK hγ1 hγ3 hα hC₀ hε,
    thm1_4_Tmax K γ α lam C₀ C₁ (1 / 100), thm1_4_Tmax_pos hK hγ1 hγ3 hα hC₀ hε,
    hbd, hblow⟩

/-- Corollary of Theorem 2.3 (`\ref{thm1.4}`): no global `C¹` Euler solution exists when
`1 < γ < 3`, `λ ≠ 1`, and initial data satisfy (1.10) together with (1.12) or (1.13). -/
theorem thm1_4_no_global_solution {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
    ∃ K₃ > 0, ∃ K₄ > 0,
      ∀ {τ₀ u₀ : ℝ → ℝ}, InitBound110 C₀ τ₀ u₀ →
        ¬ ∃ τ u : ℝ × ℝ → ℝ,
          (∀ T > 0, IsEulerSolution K γ α lam T τ₀ u₀ τ u) ∧
          (∃ x₀,
            px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
            px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₃ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₄ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) := by
  obtain ⟨_, _, _, _, K₃, hK₃, K₄, hK₄, T_max, hT, _, hblow⟩ := thm1_4 hK hγ1 hγ3 hα hlam hC₀
  refine ⟨K₃, hK₃, K₄, hK₄, fun hinit ⟨τ, u, hglob, hdata⟩ ↦ ?_⟩
  linarith [hblow (hglob (T_max + 1) (by linarith)) hinit hdata]

/-! ### Gradient blow-up bridge for `1 < γ < 3` and `λ ≠ 1` -/

/-- Gradient blow-up link for `1 < γ < 3` and `λ ≠ 1` (Section 3.1, line 1064): under
`InitBound110`, if either `riccatiY` or `riccatiQ` diverges to `-∞` along a curve `γ_c` as
`t → T⁻`, then `|u_x(γ_c(t), t)| + |τ_x(γ_c(t), t)| → +∞` as `t → T⁻`. -/
theorem thm1_4_grad_blowup_of_riccati_atBot {K γ α lam T C₀ : ℝ} {τ₀ u₀ γ_c : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitBound110 C₀ τ₀ u₀)
    (hYQ : Tendsto (fun t ↦ riccatiY K γ α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot ∨
      Tendsto (fun t ↦ riccatiQ K γ α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (γ_c t) t| + |px τ (γ_c t) t|) (nhdsWithin T (Iio T)) atTop := by
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hinit.pos_C₀
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit.toInitBound17 le_rfl).2
  obtain ⟨C, hC, hdens⟩ := density_lower_bound_lt_three (K := K) (γ := γ) (α := α) (C₀ := C₀)
    lam hK hγ1 hγ3 hα hinit.pos_C₀
  set d_min : ℝ := densityBoundLt3 γ lam C T
  have hd_min : 0 < d_min := densityBoundLt3_pos hC h.pos_T.le
  set φ_min : ℝ := (2 * Real.sqrt (K * γ) / (γ - 1)) * d_min ^ ((γ - 1) / 2)
  have hφ_min : 0 < φ_min := mul_pos
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith))
    (Real.rpow_pos_of_pos hd_min _)
  have hφ : ∀ t ∈ Ico 0 T,
      φ_min ≤ phiFun K γ (τ (γ_c t, t)) ∧ phiFun K γ (τ (γ_c t, t)) ≤ M₀ := by
    intro t ht
    refine ⟨?_, (hbdd (γ_c t) t ht).2.2⟩
    have hd_le : d_min ≤ (τ (γ_c t, t))⁻¹ :=
      (densityBoundLt3_le_of_le hγ3 hC ht.1 ht.2.le).trans (hdens h hinit (γ_c t) t ht)
    rw [phiFun_eq_inv_rpow (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd_min.le hd_le (div_nonneg (by linarith) two_pos.le))
      (div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (by linarith))
  have hE_cont : ContinuousOn (riccatiExp γ α lam) (Icc 0 T) := by
    rw [riccatiExp_def]
    exact Real.continuous_exp.comp_continuousOn <| continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
        Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1]))
  have hc_bdd : ∀ t ∈ Ico 0 T,
      soundSpeed K γ (τ (γ_c t, t)) ≤ kC K γ * M₀ ^ ((γ + 1) / (γ - 1)) := by
    intro t ht
    rw [soundSpeed_eq_kC_mul_phi_rpow hK hγ1 (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht)).le (hφ t ht).2
        (div_nonneg (by linarith) (by linarith)))
      (kC_pos hK hγ1).le
  rcases hYQ with hY | hQ
  · exact tendsto_grad_atTop_of_abs_riemannW_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot_lt_three hK hγ1 hγ3 hα h.pos_T hφ_min hM₀
        hE_cont (fun t _ ↦ riccatiExp_pos γ α lam t) hφ (by simpa only [riccatiY_apply] using hY)
  · exact tendsto_grad_atTop_of_abs_riemannZ_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot_lt_three hK hγ1 hγ3 hα h.pos_T hφ_min hM₀
        hE_cont (fun t _ ↦ riccatiExp_pos γ α lam t) hφ (by simpa only [riccatiQ_apply] using hQ)

end Papers.arxiv_2201_07957

end
