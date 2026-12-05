module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Constant sign Green's function of a second order perturbed periodic
   problem", arXiv:2201.09843, https://arxiv.org/abs/2201.09843. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonlocalLinearBVP.Basic
public import PaperLib.Analysis.ODE.NonlocalLinearBVP.Green
public import PaperLib.Analysis.ODE.NonlocalLinearBVP.Perturbation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions, Spectrum, and Explicit Green's Function for the Perturbed Periodic BVP

This module defines the second-order perturbed periodic boundary value problem with integral
boundary conditions on `[0, 1]`,
`u''(t) + M u(t) = σ(t)`, `u(0) - u(1) = δ₁ ∫₀¹ u(s) ds`, `u'(0) - u'(1) = δ₂ ∫₀¹ u(s) ds`,
links it to the general `n`-th order nonlocal BVP framework in
`PaperLib.Analysis.ODE.NonlocalLinearBVP`, characterizes its non-resonant spectrum, defines
the explicit Green's function `G_{M, δ₁, δ₂}` across the three regimes `M > 0`, `M < 0`, and
`M = 0`, and establishes its differentiation, symmetry, continuity, and integral identities as
well as the constant-sign threshold functions `f(M)`, `g(M)`, and `k(M)`.

## Main declarations

* `Papers.arxiv_2201_09843.IsPerturbedPeriodicSol`,
  `Papers.arxiv_2201_09843.isPerturbedPeriodicSol_iff_isNonlocalTwoPointBVPSol`,
  `Papers.arxiv_2201_09843.IsNonResonant`, `Papers.arxiv_2201_09843.IsPeriodicNonResonant`,
  `Papers.arxiv_2201_09843.sinh_half_pos`, `Papers.arxiv_2201_09843.sin_half_pos_of_lt_pi`,
  `Papers.arxiv_2201_09843.cos_half_pos_of_lt_pi`.
* `Papers.arxiv_2201_09843.periodicGreenFunPos`, `Papers.arxiv_2201_09843.periodicGreenFunNeg`,
  `Papers.arxiv_2201_09843.omega1Pos`, `Papers.arxiv_2201_09843.omega2Pos`,
  `Papers.arxiv_2201_09843.omega1Neg`, `Papers.arxiv_2201_09843.omega2Neg`,
  `Papers.arxiv_2201_09843.omega1`, `Papers.arxiv_2201_09843.omega2`.
* `Papers.arxiv_2201_09843.greenFunPos`, `Papers.arxiv_2201_09843.greenFunNeg`,
  `Papers.arxiv_2201_09843.greenFunZero`, `Papers.arxiv_2201_09843.greenFun`, and
  `Papers.arxiv_2201_09843.integral_greenFun_t`.
* `Papers.arxiv_2201_09843.negUpperBound`, `Papers.arxiv_2201_09843.posLowerBound`,
  `Papers.arxiv_2201_09843.posSplitBound`, and
  `Papers.arxiv_2201_09843.posLowerBound_lt_posSplitBound`.

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- `\eqref{eg}`: `IsPerturbedPeriodicSol`, `isPerturbedPeriodicSol_iff_isNonlocalTwoPointBVPSol`.
- `\eqref{70}`, `\eqref{70_bis}`, `\eqref{e-G-1-2}`, `\eqref{e-G-0}`:
  `greenFun_eq_add_omega1`, `greenFunZero_eq_add_delta1`, `greenFunPos`, `greenFunNeg`,
  `greenFunZero`.
- `\eqref{e-g(m)}`, `\eqref{e-k(M)}`: `negUpperBound`, `posLowerBound`, `posSplitBound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 4.10
(`\`) and Corollary 5.9 (`\`).
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2201_09843

/-! ### 1. Perturbed Periodic BVP Predicate and General Nonlocal BVP Bridge -/

/-- A function `u : ℝ → ℝ` solves the second-order perturbed periodic boundary value problem
`u''(t) + M u(t) = σ(t)` on `[0, 1]` with integral boundary conditions
`u(0) - u(1) = δ₁ ∫₀¹ u(s) ds` and `u'(0) - u'(1) = δ₂ ∫₀¹ u(s) ds`. -/
def IsPerturbedPeriodicSol (M δ₁ δ₂ : ℝ) (σ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = σ t) ∧
    u 0 - u 1 = δ₁ * ∫ s in (0 : ℝ)..1, u s ∧
    derivWithin u (Icc 0 1) 0 - derivWithin u (Icc 0 1) 1 = δ₂ * ∫ s in (0 : ℝ)..1, u s

/-- Defining equality for `IsPerturbedPeriodicSol`. -/
theorem isPerturbedPeriodicSol_def (M δ₁ δ₂ : ℝ) (σ u : ℝ → ℝ) :
    IsPerturbedPeriodicSol M δ₁ δ₂ σ u =
      (ContDiffOn ℝ 2 u (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = σ t) ∧
        u 0 - u 1 = δ₁ * ∫ s in (0 : ℝ)..1, u s ∧
        derivWithin u (Icc 0 1) 0 - derivWithin u (Icc 0 1) 1 =
          δ₂ * ∫ s in (0 : ℝ)..1, u s) := by
  unfold IsPerturbedPeriodicSol; rfl

@[simp, grind =]
theorem isPerturbedPeriodicSol_iff (M δ₁ δ₂ : ℝ) (σ u : ℝ → ℝ) :
    IsPerturbedPeriodicSol M δ₁ δ₂ σ u ↔
      ContDiffOn ℝ 2 u (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = σ t) ∧
        u 0 - u 1 = δ₁ * ∫ s in (0 : ℝ)..1, u s ∧
        derivWithin u (Icc 0 1) 0 - derivWithin u (Icc 0 1) 1 =
          δ₂ * ∫ s in (0 : ℝ)..1, u s := by
  rw [isPerturbedPeriodicSol_def]

/-- Left-endpoint periodic boundary coefficient matrix `α = I₂`. -/
def periodicBCAlpha : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0

/-- Right-endpoint periodic boundary coefficient matrix `β = -I₂`. -/
def periodicBCBeta : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then -1 else 0

/-- Rank-one nonlocal perturbation vector `(δ₁, δ₂)`. -/
def periodicDeltaVec (δ₁ δ₂ : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then δ₁ else δ₂

/-- Equivalence between `IsPerturbedPeriodicSol` and `ODE.IsNonlocalTwoPointBVPSol` on `[0, 1]`
for `n = 2`, zero lower-order coefficients, periodic two-point boundary conditions, and the
integral functional `C(u) = ∫₀¹ u(s) ds`. -/
theorem isPerturbedPeriodicSol_iff_isNonlocalTwoPointBVPSol (M δ₁ δ₂ : ℝ) (σ u : ℝ → ℝ) :
    IsPerturbedPeriodicSol M δ₁ δ₂ σ u ↔
      ODE.IsNonlocalTwoPointBVPSol 0 1 2 0 M periodicBCAlpha periodicBCBeta
        (ODE.integralFunctional 0 1 zero_le_one) (periodicDeltaVec δ₁ δ₂) σ u := by
  constructor
  · rintro ⟨hcd, hode, hbc1, hbc2⟩
    refine ⟨hcd, fun t ht ↦ ?_, fun i ↦ ?_⟩
    · simp only [ODE.monicNthOrderOpOn_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact hode t ht
    · rw [ODE.integralFunctional_apply]
      fin_cases i
      · simp [ODE.twoPointBoundaryFunctional_apply, Fin.sum_univ_two, periodicBCAlpha,
          periodicBCBeta, periodicDeltaVec, ← sub_eq_add_neg, hbc1]
      · simp [ODE.twoPointBoundaryFunctional_apply, Fin.sum_univ_two, periodicBCAlpha,
          periodicBCBeta, periodicDeltaVec, iteratedDerivWithin_one, ← sub_eq_add_neg, hbc2]
  · rintro ⟨hcd, hode, hbc⟩
    refine ⟨hcd, fun t ht ↦ ?_, ?_, ?_⟩
    · have h := hode t ht
      simp only [ODE.monicNthOrderOpOn_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      exact h
    · have h0 := hbc 0
      rw [ODE.integralFunctional_apply] at h0
      simpa [ODE.twoPointBoundaryFunctional_apply, Fin.sum_univ_two, periodicBCAlpha,
        periodicBCBeta, periodicDeltaVec, ← sub_eq_add_neg] using h0
    · have h1 := hbc 1
      rw [ODE.integralFunctional_apply] at h1
      simpa [ODE.twoPointBoundaryFunctional_apply, Fin.sum_univ_two, periodicBCAlpha,
        periodicBCBeta, periodicDeltaVec, iteratedDerivWithin_one, ← sub_eq_add_neg] using h1

/-! ### 2. Non-Resonance Spectrum and Trigonometric / Hyperbolic Sign Lemmas -/

/-- Non-resonance condition for the perturbed periodic BVP: `(M, δ₂)` lies outside the spectrum
`{δ₂ = M} ∪ {M = 4 k² π² | k ≥ 1}`. -/
def IsNonResonant (M δ₂ : ℝ) : Prop :=
  δ₂ ≠ M ∧ ∀ k : ℕ, 1 ≤ k → M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2

/-- Defining equality for `IsNonResonant`. -/
theorem isNonResonant_def (M δ₂ : ℝ) :
    IsNonResonant M δ₂ =
      (δ₂ ≠ M ∧ ∀ k : ℕ, 1 ≤ k → M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2) := by
  unfold IsNonResonant; rfl

@[simp, grind =]
theorem isNonResonant_iff (M δ₂ : ℝ) :
    IsNonResonant M δ₂ ↔ δ₂ ≠ M ∧ ∀ k : ℕ, 1 ≤ k → M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by
  rw [isNonResonant_def]

/-- Non-resonance condition for the unperturbed homogeneous periodic problem (`δ₁ = δ₂ = 0`):
`M ≠ 4 k² π²` for all `k : ℕ`. -/
def IsPeriodicNonResonant (M : ℝ) : Prop :=
  ∀ k : ℕ, M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2

/-- Defining equality for `IsPeriodicNonResonant`. -/
theorem isPeriodicNonResonant_def (M : ℝ) :
    IsPeriodicNonResonant M = (∀ k : ℕ, M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2) := by
  unfold IsPeriodicNonResonant; rfl

@[simp, grind =]
theorem isPeriodicNonResonant_iff (M : ℝ) :
    IsPeriodicNonResonant M ↔ ∀ k : ℕ, M ≠ 4 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by
  rw [isPeriodicNonResonant_def]

/-- A parameter `M < π²` with `δ₂ ≠ M` is automatically non-resonant. -/
theorem isNonResonant_of_lt_pi_sq {M δ₂ : ℝ} (hM : M < Real.pi ^ 2) (hδ : δ₂ ≠ M) :
    IsNonResonant M δ₂ := by
  refine ⟨hδ, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- For `M = m²` with `m > 0`, `IsNonResonant (m ^ 2) δ₂` implies `sin (m / 2) ≠ 0`. -/
theorem sin_half_ne_zero_of_isNonResonant {m δ₂ : ℝ} (hm : 0 < m)
    (hNR : IsNonResonant (m ^ 2) δ₂) : Real.sin (m / 2) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨n, hn⟩
  have hn_pos : (0 : ℤ) < n := by
    by_contra hle
    push Not at hle
    have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    have : (n : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnr Real.pi_pos.le
    linarith
  lift n to ℕ using hn_pos.le with k
  have hk : 1 ≤ k := by omega
  have hM : m ^ 2 = 4 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by
    have hn' : (k : ℝ) * Real.pi = m / 2 := by exact_mod_cast hn
    have hm_eq : m = 2 * (k : ℝ) * Real.pi := by linarith
    rw [hm_eq]; ring
  exact hNR.2 k hk hM

/-- For `m > 0`, `sin (m / 2) ≠ 0` is equivalent to `IsPeriodicNonResonant (m ^ 2)`. -/
theorem isPeriodicNonResonant_sq_iff {m : ℝ} (hm : 0 < m) :
    IsPeriodicNonResonant (m ^ 2) ↔ Real.sin (m / 2) ≠ 0 := by
  constructor
  · intro hP
    exact sin_half_ne_zero_of_isNonResonant hm (δ₂ := 0)
      ⟨(sq_pos_of_pos hm).ne, fun k _ ↦ hP k⟩
  · intro hsin k hk
    by_cases hk0 : k = 0
    · subst hk0; norm_num at hk; exact hm.ne' hk
    · have hm_eq : m = 2 * (k : ℝ) * Real.pi := by
        have hsq : m ^ 2 = (2 * (k : ℝ) * Real.pi) ^ 2 := by rw [hk]; ring
        have hpos : 0 ≤ 2 * (k : ℝ) * Real.pi := by positivity
        nlinarith [sq_nonneg (m - 2 * (k : ℝ) * Real.pi)]
      apply hsin
      have : m / 2 = (k : ℝ) * Real.pi := by linarith
      rw [this, Real.sin_nat_mul_pi]

/-- For `m > 0`, `sinh (m / 2) > 0`. -/
theorem sinh_half_pos {m : ℝ} (hm : 0 < m) : 0 < Real.sinh (m / 2) :=
  Real.sinh_pos_iff.mpr (by linarith)

/-- For `0 < m < π`, `sin (m / 2) > 0`. -/
theorem sin_half_pos_of_lt_pi {m : ℝ} (hm : 0 < m) (hmpi : m < Real.pi) :
    0 < Real.sin (m / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- For `0 < m < π`, `cos (m / 2) > 0`. -/
theorem cos_half_pos_of_lt_pi {m : ℝ} (hm : 0 < m) (hmpi : m < Real.pi) :
    0 < Real.cos (m / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-! ### 3. Periodic Green's Function and Basis Solutions `ω₁, ω₂` -/

/-- Periodic Green's function `G_{m², 0, 0}(t, s)` for `M = m² > 0`. -/
noncomputable def periodicGreenFunPos (m t s : ℝ) : ℝ :=
  (1 / (2 * m * Real.sin (m / 2))) *
    (if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s)))

/-- Defining equality for `periodicGreenFunPos`. -/
theorem periodicGreenFunPos_def (m t s : ℝ) :
    periodicGreenFunPos m t s =
      (1 / (2 * m * Real.sin (m / 2))) *
        (if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s))) := by
  unfold periodicGreenFunPos; rfl

/-- Periodic Green's function `G_{-m², 0, 0}(t, s)` for `M = -m² < 0`. -/
noncomputable def periodicGreenFunNeg (m t s : ℝ) : ℝ :=
  (1 / (2 * m * Real.sinh (m / 2))) *
    (-(if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))))

/-- Defining equality for `periodicGreenFunNeg`. -/
theorem periodicGreenFunNeg_def (m t s : ℝ) :
    periodicGreenFunNeg m t s =
      (1 / (2 * m * Real.sinh (m / 2))) *
        (-(if s ≤ t then Real.cosh (m * (1 / 2 + s - t))
          else Real.cosh (m * (1 / 2 + t - s)))) := by
  unfold periodicGreenFunNeg; rfl

/-- Exponential representation of `periodicGreenFunNeg` matching the source paper's formula. -/
theorem periodicGreenFunNeg_eq_exp {m : ℝ} (hm : m ≠ 0) (t s : ℝ) :
    periodicGreenFunNeg m t s =
      (if s ≤ t then Real.exp (m * (1 + s - t)) + Real.exp (m * (t - s))
        else Real.exp (m * (1 + t - s)) + Real.exp (m * (s - t))) /
        (2 * m * (1 - Real.exp m)) := by
  have hden1 : Real.exp m - 1 = 2 * Real.exp (m / 2) * Real.sinh (m / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (m / 2) * Real.exp (m / 2) = Real.exp m := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (m / 2) * Real.exp (-(m / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  have hne : Real.sinh (m / 2) ≠ 0 := by
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · exact (Real.sinh_neg_iff.mpr (by linarith : m / 2 < 0)).ne
    · exact absurd rfl hm
    · exact (sinh_half_pos hpos).ne'
  have hne_exp : 1 - Real.exp m ≠ 0 := by
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have := Real.exp_lt_one_iff.mpr hneg; linarith
    · exact absurd rfl hm
    · have := Real.one_lt_exp_iff.mpr hpos; linarith
  have hcosh_id : ∀ x : ℝ,
      Real.cosh (m * (1 / 2 + x)) * Real.exp (m / 2) =
        (Real.exp (m * (1 + x)) + Real.exp (m * (-x))) / 2 := fun x ↦ by
    rw [Real.cosh_eq]
    have e1 : Real.exp (m * (1 / 2 + x)) * Real.exp (m / 2) = Real.exp (m * (1 + x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(m * (1 / 2 + x))) * Real.exp (m / 2) = Real.exp (m * (-x)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hfrac : ∀ x : ℝ,
      (1 / (2 * m * Real.sinh (m / 2))) * (-Real.cosh (m * (1 / 2 + x))) =
        (Real.exp (m * (1 + x)) + Real.exp (m * (-x))) / (2 * m * (1 - Real.exp m)) := fun x ↦ by
    have h := hcosh_id x
    have h1 : 1 - Real.exp m = -(2 * Real.exp (m / 2) * Real.sinh (m / 2)) := by linarith
    have hkey : -Real.cosh (m * (1 / 2 + x)) * (1 - Real.exp m) =
        Real.sinh (m / 2) * (Real.exp (m * (1 + x)) + Real.exp (m * (-x))) := by
      calc -Real.cosh (m * (1 / 2 + x)) * (1 - Real.exp m)
          = 2 * Real.sinh (m / 2) * (Real.cosh (m * (1 / 2 + x)) * Real.exp (m / 2)) := by
              rw [h1]; ring
        _ = Real.sinh (m / 2) * (Real.exp (m * (1 + x)) + Real.exp (m * (-x))) := by
              rw [h]; ring
    rw [one_div, inv_mul_eq_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero two_ne_zero hm) hne)
      (mul_ne_zero (mul_ne_zero two_ne_zero hm) hne_exp)]
    calc -Real.cosh (m * (1 / 2 + x)) * (2 * m * (1 - Real.exp m))
        = 2 * m * (-Real.cosh (m * (1 / 2 + x)) * (1 - Real.exp m)) := by ring
      _ = 2 * m * (Real.sinh (m / 2) * (Real.exp (m * (1 + x)) + Real.exp (m * (-x)))) := by
            rw [hkey]
      _ = (Real.exp (m * (1 + x)) + Real.exp (m * (-x))) * (2 * m * Real.sinh (m / 2)) := by ring
  rw [periodicGreenFunNeg_def]
  split_ifs
  · have e1 : m * (1 / 2 + s - t) = m * (1 / 2 + (s - t)) := by ring
    have e2 : m * (1 + (s - t)) = m * (1 + s - t) := by ring
    have e3 : m * -(s - t) = m * (t - s) := by ring
    rw [e1, hfrac (s - t), e2, e3]
  · have e1 : m * (1 / 2 + t - s) = m * (1 / 2 + (t - s)) := by ring
    have e2 : m * (1 + (t - s)) = m * (1 + t - s) := by ring
    have e3 : m * -(t - s) = m * (s - t) := by ring
    rw [e1, hfrac (t - s), e2, e3]

/-- Basis solution `ω₂(t)` for `M = m² > 0`. -/
noncomputable def omega2Pos (m t : ℝ) : ℝ :=
  Real.cos (m * (1 / 2 - t)) / (2 * m * Real.sin (m / 2))

/-- Defining equality for `omega2Pos`. -/
theorem omega2Pos_def (m t : ℝ) :
    omega2Pos m t = Real.cos (m * (1 / 2 - t)) / (2 * m * Real.sin (m / 2)) := by
  unfold omega2Pos; rfl

/-- Basis solution `ω₁(t) = ω₂'(t)` for `M = m² > 0`. -/
noncomputable def omega1Pos (m t : ℝ) : ℝ :=
  Real.sin (m * (1 / 2 - t)) / (2 * Real.sin (m / 2))

/-- Defining equality for `omega1Pos`. -/
theorem omega1Pos_def (m t : ℝ) :
    omega1Pos m t = Real.sin (m * (1 / 2 - t)) / (2 * Real.sin (m / 2)) := by
  unfold omega1Pos; rfl

/-- Basis solution `ω₂(t)` for `M = -m² < 0`. -/
noncomputable def omega2Neg (m t : ℝ) : ℝ :=
  -Real.cosh (m * (1 / 2 - t)) / (2 * m * Real.sinh (m / 2))

/-- Defining equality for `omega2Neg`. -/
theorem omega2Neg_def (m t : ℝ) :
    omega2Neg m t = -Real.cosh (m * (1 / 2 - t)) / (2 * m * Real.sinh (m / 2)) := by
  unfold omega2Neg; rfl

/-- Basis solution `ω₁(t) = ω₂'(t)` for `M = -m² < 0`. -/
noncomputable def omega1Neg (m t : ℝ) : ℝ :=
  Real.sinh (m * (1 / 2 - t)) / (2 * Real.sinh (m / 2))

/-- Defining equality for `omega1Neg`. -/
theorem omega1Neg_def (m t : ℝ) :
    omega1Neg m t = Real.sinh (m * (1 / 2 - t)) / (2 * Real.sinh (m / 2)) := by
  unfold omega1Neg; rfl

/-- Unified basis solution `ω₁(M, t)` (dispatched on the sign of `M`; `0` at `M = 0`). -/
noncomputable def omega1 (M t : ℝ) : ℝ :=
  if 0 < M then omega1Pos (Real.sqrt M) t
  else if M < 0 then omega1Neg (Real.sqrt (-M)) t
  else 0

/-- Defining equality for `omega1`. -/
theorem omega1_def (M t : ℝ) :
    omega1 M t =
      if 0 < M then omega1Pos (Real.sqrt M) t
      else if M < 0 then omega1Neg (Real.sqrt (-M)) t
      else 0 := by
  unfold omega1; rfl

/-- Unified basis solution `ω₂(M, t)` (dispatched on the sign of `M`; `0` at `M = 0`). -/
noncomputable def omega2 (M t : ℝ) : ℝ :=
  if 0 < M then omega2Pos (Real.sqrt M) t
  else if M < 0 then omega2Neg (Real.sqrt (-M)) t
  else 0

/-- Defining equality for `omega2`. -/
theorem omega2_def (M t : ℝ) :
    omega2 M t =
      if 0 < M then omega2Pos (Real.sqrt M) t
      else if M < 0 then omega2Neg (Real.sqrt (-M)) t
      else 0 := by
  unfold omega2; rfl

@[simp, grind =]
theorem omega1_of_pos {M : ℝ} (hM : 0 < M) (t : ℝ) :
    omega1 M t = omega1Pos (Real.sqrt M) t := by rw [omega1_def]; split_ifs; rfl

@[simp, grind =]
theorem omega1_of_neg {M : ℝ} (hM : M < 0) (t : ℝ) :
    omega1 M t = omega1Neg (Real.sqrt (-M)) t := by
  rw [omega1_def]; split_ifs with h1
  · linarith
  · rfl

@[simp, grind =]
theorem omega1_zero_param (t : ℝ) : omega1 0 t = 0 := by simp [omega1_def]

@[simp, grind =]
theorem omega2_of_pos {M : ℝ} (hM : 0 < M) (t : ℝ) :
    omega2 M t = omega2Pos (Real.sqrt M) t := by rw [omega2_def]; split_ifs; rfl

@[simp, grind =]
theorem omega2_of_neg {M : ℝ} (hM : M < 0) (t : ℝ) :
    omega2 M t = omega2Neg (Real.sqrt (-M)) t := by
  rw [omega2_def]; split_ifs with h1
  · linarith
  · rfl

@[simp, grind =]
theorem omega2_zero_param (t : ℝ) : omega2 0 t = 0 := by simp [omega2_def]

/-- `ω₂` has derivative `ω₁` everywhere on `ℝ`. -/
theorem hasDerivAt_omega2 {M : ℝ} (hM : M ≠ 0) (t : ℝ) :
    HasDerivAt (omega2 M) (omega1 M t) t := by
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · have hm : 0 < Real.sqrt (-M) := Real.sqrt_pos.mpr (by linarith)
    have hfun : omega2 M = omega2Neg (Real.sqrt (-M)) := funext (omega2_of_neg hneg)
    rw [hfun, omega1_of_neg hneg]
    have h1 : HasDerivAt (fun x ↦ Real.sqrt (-M) * (1 / 2 - x)) (-Real.sqrt (-M)) t := by
      have := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul (Real.sqrt (-M))
      simpa using this
    have h2 : HasDerivAt (fun x ↦ -Real.cosh (Real.sqrt (-M) * (1 / 2 - x)))
        (Real.sinh (Real.sqrt (-M) * (1 / 2 - t)) * Real.sqrt (-M)) t := by
      convert (h1.cosh).neg using 1; ring
    have h3 := h2.div_const (2 * Real.sqrt (-M) * Real.sinh (Real.sqrt (-M) / 2))
    convert h3 using 1
    · ext x; rw [omega2Neg_def]
    · rw [omega1Neg_def]
      have hne : Real.sqrt (-M) ≠ 0 := hm.ne'
      field_simp
  · have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
    have hfun : omega2 M = omega2Pos (Real.sqrt M) := funext (omega2_of_pos hpos)
    rw [hfun, omega1_of_pos hpos]
    have h1 : HasDerivAt (fun x ↦ Real.sqrt M * (1 / 2 - x)) (-Real.sqrt M) t := by
      have := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul (Real.sqrt M)
      simpa using this
    have h2 : HasDerivAt (fun x ↦ Real.cos (Real.sqrt M * (1 / 2 - x)))
        (Real.sin (Real.sqrt M * (1 / 2 - t)) * Real.sqrt M) t := by
      convert h1.cos using 1; ring
    have h3 := h2.div_const (2 * Real.sqrt M * Real.sin (Real.sqrt M / 2))
    convert h3 using 1
    · ext x; rw [omega2Pos_def]
    · rw [omega1Pos_def]
      have hne : Real.sqrt M ≠ 0 := hm.ne'
      field_simp

/-- `ω₁(M, t) = (ω₂(M, ·))'(t)` for `M ≠ 0`. -/
theorem omega1_eq_deriv_omega2 {M : ℝ} (hM : M ≠ 0) (t : ℝ) :
    omega1 M t = deriv (omega2 M) t :=
  (hasDerivAt_omega2 hM t).deriv.symm

/-- `ω₁` has derivative `-M * ω₂` everywhere on `ℝ`. -/
theorem hasDerivAt_omega1 {M : ℝ} (hM : M ≠ 0) (t : ℝ) :
    HasDerivAt (omega1 M) (-M * omega2 M t) t := by
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · have hm : 0 < Real.sqrt (-M) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (-M) ^ 2 = -M := Real.sq_sqrt (by linarith)
    have hfun : omega1 M = omega1Neg (Real.sqrt (-M)) := funext (omega1_of_neg hneg)
    rw [hfun, omega2_of_neg hneg]
    have h1 : HasDerivAt (fun x ↦ Real.sqrt (-M) * (1 / 2 - x)) (-Real.sqrt (-M)) t := by
      have := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul (Real.sqrt (-M))
      simpa using this
    have h2 := (h1.sinh).div_const (2 * Real.sinh (Real.sqrt (-M) / 2))
    convert h2 using 1
    · ext x; rw [omega1Neg_def]
    · rw [omega2Neg_def]
      have hne : Real.sqrt (-M) ≠ 0 := hm.ne'
      field_simp
      rw [hsq]; ring
  · have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hpos.le
    have hfun : omega1 M = omega1Pos (Real.sqrt M) := funext (omega1_of_pos hpos)
    rw [hfun, omega2_of_pos hpos]
    have h1 : HasDerivAt (fun x ↦ Real.sqrt M * (1 / 2 - x)) (-Real.sqrt M) t := by
      have := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul (Real.sqrt M)
      simpa using this
    have h2 := (h1.sin).div_const (2 * Real.sin (Real.sqrt M / 2))
    convert h2 using 1
    · ext x; rw [omega1Pos_def]
    · rw [omega2Pos_def]
      have hne : Real.sqrt M ≠ 0 := hm.ne'
      field_simp
      rw [hsq]

/-- Symmetry `ω₁(M, 1 - t) = -ω₁(M, t)`. -/
theorem omega1_symm (M t : ℝ) : omega1 M (1 - t) = -omega1 M t := by
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · rw [omega1_of_neg hneg, omega1_of_neg hneg, omega1Neg_def, omega1Neg_def]
    have : Real.sqrt (-M) * (1 / 2 - (1 - t)) = -(Real.sqrt (-M) * (1 / 2 - t)) := by ring
    rw [this, Real.sinh_neg, neg_div]
  · simp
  · rw [omega1_of_pos hpos, omega1_of_pos hpos, omega1Pos_def, omega1Pos_def]
    have : Real.sqrt M * (1 / 2 - (1 - t)) = -(Real.sqrt M * (1 / 2 - t)) := by ring
    rw [this, Real.sin_neg, neg_div]

/-- Symmetry `ω₂(M, 1 - t) = ω₂(M, t)`. -/
theorem omega2_symm (M t : ℝ) : omega2 M (1 - t) = omega2 M t := by
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · rw [omega2_of_neg hneg, omega2_of_neg hneg, omega2Neg_def, omega2Neg_def]
    have : Real.sqrt (-M) * (1 / 2 - (1 - t)) = -(Real.sqrt (-M) * (1 / 2 - t)) := by ring
    rw [this, Real.cosh_neg]
  · simp
  · rw [omega2_of_pos hpos, omega2_of_pos hpos, omega2Pos_def, omega2Pos_def]
    have : Real.sqrt M * (1 / 2 - (1 - t)) = -(Real.sqrt M * (1 / 2 - t)) := by ring
    rw [this, Real.cos_neg]

/-- Endpoint value `ω₁(M, 0) = 1 / 2` for periodic non-resonant `M`. -/
theorem omega1_zero {M : ℝ} (hP : IsPeriodicNonResonant M) : omega1 M 0 = 1 / 2 := by
  have hM : M ≠ 0 := by simpa using hP 0
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [omega1_of_neg hneg, omega1Neg_def]
    have hne : Real.sinh (Real.sqrt (-M) / 2) ≠ 0 :=
      (sinh_half_pos (Real.sqrt_pos.mpr (by linarith))).ne'
    have : Real.sqrt (-M) * (1 / 2 - 0) = Real.sqrt (-M) / 2 := by ring
    rw [this]; field_simp
  · rw [omega1_of_pos hpos, omega1Pos_def]
    have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
    have hP' : IsPeriodicNonResonant (Real.sqrt M ^ 2) := by rwa [Real.sq_sqrt hpos.le]
    have hne : Real.sin (Real.sqrt M / 2) ≠ 0 := (isPeriodicNonResonant_sq_iff hm).mp hP'
    have : Real.sqrt M * (1 / 2 - 0) = Real.sqrt M / 2 := by ring
    rw [this]; field_simp

/-- Endpoint value `ω₁(M, 1) = -1 / 2` for periodic non-resonant `M`. -/
theorem omega1_one {M : ℝ} (hP : IsPeriodicNonResonant M) : omega1 M 1 = -1 / 2 := by
  have := omega1_symm M 0
  simp only [sub_zero] at this
  rw [this, omega1_zero hP]; ring

/-- Relation `ω₂(M, t) = G_{M, 0, 0}(t, 0)` for `0 ≤ t`. -/
theorem omega2Pos_eq_periodicGreenFunPos_zero (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    omega2Pos m t = periodicGreenFunPos m t 0 := by
  rw [omega2Pos_def, periodicGreenFunPos_def]
  split_ifs
  have : m * (1 / 2 + 0 - t) = m * (1 / 2 - t) := by ring
  rw [this]; ring

/-- Relation `ω₂(M, t) = G_{M, 0, 0}(t, 0)` for `M = -m²` and `0 ≤ t`. -/
theorem omega2Neg_eq_periodicGreenFunNeg_zero (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    omega2Neg m t = periodicGreenFunNeg m t 0 := by
  rw [omega2Neg_def, periodicGreenFunNeg_def]
  split_ifs
  have : m * (1 / 2 + 0 - t) = m * (1 / 2 - t) := by ring
  rw [this]; ring

/-- `∫₀¹ ω₁(M, t) dt = 0`. -/
theorem integral_omega1_eq_zero (M : ℝ) : ∫ t in (0 : ℝ)..1, omega1 M t = 0 := by
  have h1 : (∫ t in (0 : ℝ)..1, omega1 M (1 - t)) = ∫ t in (0 : ℝ)..1, omega1 M t := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ omega1 M x) (1 : ℝ)]
    norm_num
  have h2 : (∫ t in (0 : ℝ)..1, omega1 M (1 - t)) = -(∫ t in (0 : ℝ)..1, omega1 M t) := by
    simp_rw [omega1_symm, intervalIntegral.integral_neg]
  linarith

/-- `∫₀¹ ω₂(M, t) dt = 1 / M` for periodic non-resonant `M`. -/
theorem integral_omega2_eq_inv {M : ℝ} (hP : IsPeriodicNonResonant M) :
    ∫ t in (0 : ℝ)..1, omega2 M t = 1 / M := by
  have hM : M ≠ 0 := by simpa using hP 0
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ -(1 / M) * omega1 M x) (omega2 M t) t := fun t _ ↦ by
    have h := (hasDerivAt_omega1 hM t).const_mul (-(1 / M))
    convert h using 1
    field_simp
  have hcont : Continuous (omega2 M) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_omega2 hM t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [omega1_one hP, omega1_zero hP]
  field_simp; ring

/-- For `M < π²` and `M ≠ 0`, `ω₁(M, ·)` is strictly decreasing on `[0, 1]`. -/
theorem omega1_strictAntiOn {M : ℝ} (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0) :
    StrictAntiOn (omega1 M) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_omega1 hM0 t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_omega1 hM0 t).deriv]
    rcases lt_or_gt_of_ne hM0 with hneg | hpos
    · rw [omega2_of_neg hneg, omega2Neg_def]
      have hm : 0 < Real.sqrt (-M) := Real.sqrt_pos.mpr (by linarith)
      have hsinh : 0 < Real.sinh (Real.sqrt (-M) / 2) := sinh_half_pos hm
      have hcosh : 0 < Real.cosh (Real.sqrt (-M) * (1 / 2 - t)) := Real.cosh_pos _
      have h1 : -M * (-Real.cosh (Real.sqrt (-M) * (1 / 2 - t)) /
          (2 * Real.sqrt (-M) * Real.sinh (Real.sqrt (-M) / 2))) =
          -((-M) * Real.cosh (Real.sqrt (-M) * (1 / 2 - t)) /
          (2 * Real.sqrt (-M) * Real.sinh (Real.sqrt (-M) / 2))) := by ring
      rw [h1, neg_lt_zero]
      have hposM : 0 < -M := by linarith
      positivity
    · rw [omega2_of_pos hpos, omega2Pos_def]
      have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
      have hmpi : Real.sqrt M < Real.pi := by
        rw [Real.sqrt_lt' Real.pi_pos]; exact hM
      have hsin : 0 < Real.sin (Real.sqrt M / 2) := sin_half_pos_of_lt_pi hm hmpi
      have hcos : 0 < Real.cos (Real.sqrt M * (1 / 2 - t)) := by
        apply Real.cos_pos_of_mem_Ioo
        have h1 : |1 / 2 - t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h2 : |Real.sqrt M * (1 / 2 - t)| < Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hm]
          nlinarith [abs_nonneg (1 / 2 - t)]
        exact abs_lt.mp h2
      have h1 : -M * (Real.cos (Real.sqrt M * (1 / 2 - t)) /
          (2 * Real.sqrt M * Real.sin (Real.sqrt M / 2))) =
          -(M * Real.cos (Real.sqrt M * (1 / 2 - t)) /
          (2 * Real.sqrt M * Real.sin (Real.sqrt M / 2))) := by ring
      rw [h1, neg_lt_zero]
      positivity

/-! ### 4. Explicit Green's Function `G_{M, δ₁, δ₂}` and Continuity / Integral Identities -/

/-- Explicit Green's function `G_{m², δ₁, δ₂}(t, s)` for `M = m² > 0`. -/
noncomputable def greenFunPos (m δ₁ δ₂ t s : ℝ) : ℝ :=
  (1 / (2 * m * Real.sin (m / 2))) *
    ((if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s))) +
      (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) / (m ^ 2 - δ₂))

/-- Defining equality for `greenFunPos`. -/
theorem greenFunPos_def (m δ₁ δ₂ t s : ℝ) :
    greenFunPos m δ₁ δ₂ t s =
      (1 / (2 * m * Real.sin (m / 2))) *
        ((if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s))) +
          (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) /
            (m ^ 2 - δ₂)) := by
  unfold greenFunPos; rfl

/-- Explicit Green's function `G_{-m², δ₁, δ₂}(t, s)` for `M = -m² < 0`. -/
noncomputable def greenFunNeg (m δ₁ δ₂ t s : ℝ) : ℝ :=
  (1 / (2 * m * Real.sinh (m / 2))) *
    (-(if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))) +
      (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) / (m ^ 2 + δ₂))

/-- Defining equality for `greenFunNeg`. -/
theorem greenFunNeg_def (m δ₁ δ₂ t s : ℝ) :
    greenFunNeg m δ₁ δ₂ t s =
      (1 / (2 * m * Real.sinh (m / 2))) *
        (-(if s ≤ t then Real.cosh (m * (1 / 2 + s - t))
            else Real.cosh (m * (1 / 2 + t - s))) +
          (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) /
            (m ^ 2 + δ₂)) := by
  unfold greenFunNeg; rfl

/-- Explicit Green's function `G_{0, δ₁, δ₂}(t, s)` for `M = 0`. -/
noncomputable def greenFunZero (δ₁ δ₂ t s : ℝ) : ℝ :=
  (1 / (2 * δ₂)) *
    (if s ≤ t then -2 + δ₁ * (-1 + 2 * t) - s * δ₂ * (1 + s - 2 * t)
     else -2 + δ₁ * (-1 + 2 * t) - δ₂ * (s - 1) * (s - 2 * t))

/-- Defining equality for `greenFunZero`. -/
theorem greenFunZero_def (δ₁ δ₂ t s : ℝ) :
    greenFunZero δ₁ δ₂ t s =
      (1 / (2 * δ₂)) *
        (if s ≤ t then -2 + δ₁ * (-1 + 2 * t) - s * δ₂ * (1 + s - 2 * t)
         else -2 + δ₁ * (-1 + 2 * t) - δ₂ * (s - 1) * (s - 2 * t)) := by
  unfold greenFunZero; rfl

/-- Unified Green's function `G_{M, δ₁, δ₂}(t, s)` of the perturbed periodic BVP across all
regimes `M > 0`, `M < 0`, and `M = 0`. -/
noncomputable def greenFun (M δ₁ δ₂ t s : ℝ) : ℝ :=
  if 0 < M then greenFunPos (Real.sqrt M) δ₁ δ₂ t s
  else if M < 0 then greenFunNeg (Real.sqrt (-M)) δ₁ δ₂ t s
  else greenFunZero δ₁ δ₂ t s

/-- Defining equality for `greenFun`. -/
theorem greenFun_def (M δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s =
      if 0 < M then greenFunPos (Real.sqrt M) δ₁ δ₂ t s
      else if M < 0 then greenFunNeg (Real.sqrt (-M)) δ₁ δ₂ t s
      else greenFunZero δ₁ δ₂ t s := by
  unfold greenFun; rfl

@[simp, grind =]
theorem greenFun_of_pos {M : ℝ} (hM : 0 < M) (δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s = greenFunPos (Real.sqrt M) δ₁ δ₂ t s := by
  rw [greenFun_def]; split_ifs; rfl

theorem greenFun_of_sq_pos {m : ℝ} (hm : 0 < m) (δ₁ δ₂ t s : ℝ) :
    greenFun (m ^ 2) δ₁ δ₂ t s = greenFunPos m δ₁ δ₂ t s := by
  rw [greenFun_of_pos (sq_pos_of_pos hm), Real.sqrt_sq hm.le]

@[simp, grind =]
theorem greenFun_of_neg {M : ℝ} (hM : M < 0) (δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s = greenFunNeg (Real.sqrt (-M)) δ₁ δ₂ t s := by
  rw [greenFun_def]; split_ifs with h1
  · linarith
  · rfl

theorem greenFun_of_neg_sq {m : ℝ} (hm : 0 < m) (δ₁ δ₂ t s : ℝ) :
    greenFun (-(m ^ 2)) δ₁ δ₂ t s = greenFunNeg m δ₁ δ₂ t s := by
  have hneg : -(m ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hm)
  rw [greenFun_of_neg hneg, neg_neg, Real.sqrt_sq hm.le]

@[simp, grind =]
theorem greenFun_zero (δ₁ δ₂ t s : ℝ) :
    greenFun 0 δ₁ δ₂ t s = greenFunZero δ₁ δ₂ t s := by
  simp [greenFun_def]

/-- Additive decomposition `G_{M, δ₁, δ₂}(t, s) = G_{M, 0, δ₂}(t, s) + δ₁ ω₁(M, t) / (M - δ₂)`
for `M ≠ 0` (matching `\eqref{70_bis}` and `\eqref{e-G-1-2}`). -/
theorem greenFun_eq_add_omega1 {M : ℝ} (hM : M ≠ 0) (δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s = greenFun M 0 δ₂ t s + δ₁ * omega1 M t / (M - δ₂) := by
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · have hm : 0 < Real.sqrt (-M) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (-M) ^ 2 = -M := Real.sq_sqrt (by linarith)
    rw [greenFun_of_neg hneg, greenFun_of_neg hneg, omega1_of_neg hneg,
      greenFunNeg_def, greenFunNeg_def, omega1Neg_def]
    have hden : Real.sqrt (-M) ^ 2 + δ₂ = -(M - δ₂) := by linarith
    rw [hden]
    have hm0 : Real.sqrt (-M) ≠ 0 := hm.ne'
    by_cases hMd : M - δ₂ = 0
    · simp [hMd]
    · by_cases hsh : Real.sinh (Real.sqrt (-M) / 2) = 0
      · simp [hsh]
      · field_simp; ring
  · have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hpos.le
    rw [greenFun_of_pos hpos, greenFun_of_pos hpos, omega1_of_pos hpos,
      greenFunPos_def, greenFunPos_def, omega1Pos_def]
    rw [hsq]
    have hm0 : Real.sqrt M ≠ 0 := hm.ne'
    by_cases hMd : M - δ₂ = 0
    · simp [hMd]
    · by_cases hsn : Real.sin (Real.sqrt M / 2) = 0
      · simp [hsn]
      · field_simp; ring

/-- Decomposition of `G_{M, 0, δ₂}` in terms of `G_{M, 0, 0}` and `ω₂` for `M = m² > 0`. -/
theorem greenFunPos_zero_eq (m δ₂ t s : ℝ) :
    greenFunPos m 0 δ₂ t s =
      periodicGreenFunPos m t s + δ₂ / (m ^ 2 - δ₂) * omega2Pos m t := by
  rw [greenFunPos_def, periodicGreenFunPos_def, omega2Pos_def]
  ring

/-- Decomposition of `G_{M, 0, δ₂}` in terms of `G_{M, 0, 0}` and `ω₂` for `M = -m² < 0`. -/
theorem greenFunNeg_zero_eq (m δ₂ t s : ℝ) :
    greenFunNeg m 0 δ₂ t s =
      periodicGreenFunNeg m t s + δ₂ / (-(m ^ 2) - δ₂) * omega2Neg m t := by
  rw [greenFunNeg_def, periodicGreenFunNeg_def, omega2Neg_def]
  have : -(m ^ 2) - δ₂ = -(m ^ 2 + δ₂) := by ring
  rw [this, div_neg]; ring

/-- Decomposition of `G_{0, δ₁, δ₂}` into `G_{0, 0, δ₂}` plus the linear `δ₁` term
(matching `\eqref{e-G-0}`). -/
theorem greenFunZero_eq_add_delta1 (δ₁ δ₂ t s : ℝ) :
    greenFunZero δ₁ δ₂ t s = greenFunZero 0 δ₂ t s + δ₁ * (t - 1 / 2) / δ₂ := by
  rw [greenFunZero_def, greenFunZero_def]
  split_ifs <;> ring

/-- Explicit closed form of `G_{0, 0, δ₂}(t, s)` in terms of `|t - s|` for `δ₂ ≠ 0`. -/
theorem greenFunZero_zero_eq_abs {δ₂ : ℝ} (hδ₂ : δ₂ ≠ 0) (t s : ℝ) :
    greenFunZero 0 δ₂ t s = -1 / δ₂ + (|t - s| * (1 - |t - s|) - t * (1 - t)) / 2 := by
  rw [greenFunZero_def]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp; ring
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    field_simp; ring

/-- Joint continuity of `greenFun M δ₁ δ₂` on `ℝ × ℝ`. -/
theorem continuous_greenFun (M δ₁ δ₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greenFun M δ₁ δ₂ p.1 p.2) := by
  simp_rw [greenFun_def]
  split_ifs
  · simp_rw [greenFunPos_def]
    refine continuous_const.mul (Continuous.add ?_ ?_)
    · have h_eq : ∀ p : ℝ × ℝ,
          (if p.2 ≤ p.1 then Real.cos (Real.sqrt M * (1 / 2 + p.2 - p.1))
           else Real.cos (Real.sqrt M * (1 / 2 + p.1 - p.2))) =
          Real.cos (Real.sqrt M * (1 / 2 - |p.1 - p.2|)) := fun p ↦ by
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; congr 1; ring
        · push Not at h; rw [abs_of_neg (sub_neg.mpr h)]; congr 1; ring
      simp_rw [h_eq]
      fun_prop
    · fun_prop
  · simp_rw [greenFunNeg_def]
    refine continuous_const.mul (Continuous.add (Continuous.neg ?_) ?_)
    · have h_eq : ∀ p : ℝ × ℝ,
          (if p.2 ≤ p.1 then Real.cosh (Real.sqrt (-M) * (1 / 2 + p.2 - p.1))
           else Real.cosh (Real.sqrt (-M) * (1 / 2 + p.1 - p.2))) =
          Real.cosh (Real.sqrt (-M) * (1 / 2 - |p.1 - p.2|)) := fun p ↦ by
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; congr 1; ring
        · push Not at h; rw [abs_of_neg (sub_neg.mpr h)]; congr 1; ring
      simp_rw [h_eq]
      fun_prop
    · fun_prop
  · simp_rw [greenFunZero_def]
    have h_eq : ∀ p : ℝ × ℝ,
        (if p.2 ≤ p.1 then -2 + δ₁ * (-1 + 2 * p.1) - p.2 * δ₂ * (1 + p.2 - 2 * p.1)
         else -2 + δ₁ * (-1 + 2 * p.1) - δ₂ * (p.2 - 1) * (p.2 - 2 * p.1)) =
        -2 + δ₁ * (-1 + 2 * p.1) +
          δ₂ * (|p.1 - p.2| * (1 - |p.1 - p.2|) - p.1 * (1 - p.1)) := fun p ↦ by
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · push Not at h; rw [abs_of_neg (sub_neg.mpr h)]; ring
    simp_rw [h_eq]
    fun_prop

/-- Continuity of `greenFun M δ₁ δ₂` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_greenFun (M δ₁ δ₂ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greenFun M δ₁ δ₂ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
  (continuous_greenFun M δ₁ δ₂).continuousOn

/-- Continuity of `t ↦ greenFun M δ₁ δ₂ t s`. -/
theorem continuous_greenFun_left (M δ₁ δ₂ s : ℝ) :
    Continuous (fun t ↦ greenFun M δ₁ δ₂ t s) :=
  (continuous_greenFun M δ₁ δ₂).comp (Continuous.prodMk_left s)

/-- Continuity of `s ↦ greenFun M δ₁ δ₂ t s`. -/
theorem continuous_greenFun_right (M δ₁ δ₂ t : ℝ) :
    Continuous (fun s ↦ greenFun M δ₁ δ₂ t s) :=
  (continuous_greenFun M δ₁ δ₂).comp (Continuous.prodMk_right t)

private theorem integral_zero_one_eq_add_split {f : ℝ → ℝ} (hf : Continuous f)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, f t = (∫ t in (0 : ℝ)..s, f t) + ∫ t in s..1, f t := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2))
    (hint.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1))]

private theorem integral_periodicGreenFunPos_t {m : ℝ} (hm : 0 < m)
    (hsin : Real.sin (m / 2) ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, periodicGreenFunPos m t s = 1 / m ^ 2 := by
  have hcont : Continuous (fun t ↦ periodicGreenFunPos m t s) := by
    have h := continuous_greenFun_left (m ^ 2) 0 0 s
    simpa [greenFun_of_sq_pos hm, greenFunPos_zero_eq] using h
  rw [integral_zero_one_eq_add_split hcont hs]
  have h1 : (∫ t in (0 : ℝ)..s, periodicGreenFunPos m t s) =
      ∫ t in (0 : ℝ)..s, (1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + t - s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs.1
    intro t ht
    dsimp only
    rw [periodicGreenFunPos_def]
    split_ifs with h
    · exact absurd h (not_le.mpr ht.2)
    · rfl
  have h2 : (∫ t in s..1, periodicGreenFunPos m t s) =
      ∫ t in s..1, (1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + s - t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    dsimp only
    rw [periodicGreenFunPos_def]
    split_ifs with h
    · rfl
    · exact absurd ht.1 h
  rw [h1, h2]
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x ↦ (1 / (2 * m ^ 2 * Real.sin (m / 2))) * Real.sin (m * (1 / 2 + x - s)))
        ((1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + t - s))) t := fun t _ ↦ by
    have ha : HasDerivAt (fun x ↦ m * (1 / 2 + x - s)) m t := by
      have := (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).sub_const s).const_mul m
      simpa using this
    convert (ha.sin).const_mul (1 / (2 * m ^ 2 * Real.sin (m / 2))) using 1
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hd2 : ∀ t ∈ uIcc s 1,
      HasDerivAt (fun x ↦ -(1 / (2 * m ^ 2 * Real.sin (m / 2))) * Real.sin (m * (1 / 2 + s - x)))
        ((1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + s - t))) t := fun t _ ↦ by
    have ha : HasDerivAt (fun x ↦ m * (1 / 2 + s - x)) (-m) t := by
      have := ((hasDerivAt_const t (1 / 2 + s)).sub (hasDerivAt_id t)).const_mul m
      simpa using this
    convert (ha.sin).const_mul (-(1 / (2 * m ^ 2 * Real.sin (m / 2)))) using 1
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hc1 : Continuous fun t ↦ (1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + t - s)) :=
    by fun_prop
  have hc2 : Continuous fun t ↦ (1 / (2 * m * Real.sin (m / 2))) * Real.cos (m * (1 / 2 + s - t)) :=
    by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable _ _)]
  have e1 : m * (1 / 2 + s - s) = m / 2 := by ring
  have e2 : m * (1 / 2 + s - 1) = -(m * (1 / 2 + 0 - s)) := by ring
  rw [e1, e2, Real.sin_neg]
  have hm0 : m ≠ 0 := hm.ne'
  field_simp; ring

private theorem integral_periodicGreenFunNeg_t {m : ℝ} (hm : 0 < m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, periodicGreenFunNeg m t s = -(1 / m ^ 2) := by
  have hsh : Real.sinh (m / 2) ≠ 0 := (sinh_half_pos hm).ne'
  have hcont : Continuous (fun t ↦ periodicGreenFunNeg m t s) := by
    have h := continuous_greenFun_left (-(m ^ 2)) 0 0 s
    simpa [greenFun_of_neg_sq hm, greenFunNeg_zero_eq] using h
  rw [integral_zero_one_eq_add_split hcont hs]
  have h1 : (∫ t in (0 : ℝ)..s, periodicGreenFunNeg m t s) =
      ∫ t in (0 : ℝ)..s, -(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + t - s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs.1
    intro t ht
    dsimp only
    rw [periodicGreenFunNeg_def]
    split_ifs with h
    · exact absurd h (not_le.mpr ht.2)
    · ring
  have h2 : (∫ t in s..1, periodicGreenFunNeg m t s) =
      ∫ t in s..1, -(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + s - t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    dsimp only
    rw [periodicGreenFunNeg_def]
    split_ifs with h
    · ring
    · exact absurd ht.1 h
  rw [h1, h2]
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x ↦ -(1 / (2 * m ^ 2 * Real.sinh (m / 2))) * Real.sinh (m * (1 / 2 + x - s)))
        (-(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + t - s))) t := fun t _ ↦ by
    have ha : HasDerivAt (fun x ↦ m * (1 / 2 + x - s)) m t := by
      have := (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).sub_const s).const_mul m
      simpa using this
    convert (ha.sinh).const_mul (-(1 / (2 * m ^ 2 * Real.sinh (m / 2)))) using 1
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hd2 : ∀ t ∈ uIcc s 1,
      HasDerivAt (fun x ↦ (1 / (2 * m ^ 2 * Real.sinh (m / 2))) * Real.sinh (m * (1 / 2 + s - x)))
        (-(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + s - t))) t := fun t _ ↦ by
    have ha : HasDerivAt (fun x ↦ m * (1 / 2 + s - x)) (-m) t := by
      have := ((hasDerivAt_const t (1 / 2 + s)).sub (hasDerivAt_id t)).const_mul m
      simpa using this
    convert (ha.sinh).const_mul (1 / (2 * m ^ 2 * Real.sinh (m / 2))) using 1
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hc1 : Continuous fun t ↦
      -(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + t - s)) := by fun_prop
  have hc2 : Continuous fun t ↦
      -(1 / (2 * m * Real.sinh (m / 2))) * Real.cosh (m * (1 / 2 + s - t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable _ _)]
  have e1 : m * (1 / 2 + s - s) = m / 2 := by ring
  have e2 : m * (1 / 2 + s - 1) = -(m * (1 / 2 + 0 - s)) := by ring
  rw [e1, e2, Real.sinh_neg]
  have hm0 : m ≠ 0 := hm.ne'
  field_simp; ring

/-- Integral in `t` of the Green's function: `∫₀¹ G_{M, δ₁, δ₂}(t, s) dt = 1 / (M - δ₂)` for
every `s ∈ [0, 1]` and non-resonant `(M, δ₂)`. -/
theorem integral_greenFun_t {M δ₁ δ₂ s : ℝ} (hNR : IsNonResonant M δ₂)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s = 1 / (M - δ₂) := by
  have hMd : M - δ₂ ≠ 0 := sub_ne_zero.mpr hNR.1.symm
  by_cases hM : M = 0
  · subst hM
    have hδ₂ : δ₂ ≠ 0 := hNR.1
    simp_rw [greenFun_zero]
    have hcont : Continuous (fun t ↦ greenFunZero δ₁ δ₂ t s) := by
      simpa [greenFun_zero] using continuous_greenFun_left 0 δ₁ δ₂ s
    rw [integral_zero_one_eq_add_split hcont hs]
    have h1 : (∫ t in (0 : ℝ)..s, greenFunZero δ₁ δ₂ t s) =
        ∫ t in (0 : ℝ)..s, (1 / (2 * δ₂)) *
          (-2 + δ₁ * (-1 + 2 * t) - δ₂ * (s - 1) * (s - 2 * t)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1
      intro t ht
      dsimp only
      rw [greenFunZero_def]
      split_ifs with h
      · exact absurd h (not_le.mpr ht.2)
      · rfl
    have h2 : (∫ t in s..1, greenFunZero δ₁ δ₂ t s) =
        ∫ t in s..1, (1 / (2 * δ₂)) *
          (-2 + δ₁ * (-1 + 2 * t) - s * δ₂ * (1 + s - 2 * t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.2] at ht
      dsimp only
      rw [greenFunZero_def]
      split_ifs with h
      · rfl
      · exact absurd ht.1 h
    rw [h1, h2]
    have hd1 : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x ↦ (1 / (2 * δ₂)) *
            ((-2 - δ₁ - δ₂ * s * (s - 1)) * x + (δ₁ + δ₂ * (s - 1)) * x ^ 2))
          ((1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * t) - δ₂ * (s - 1) * (s - 2 * t))) t := fun t _ ↦ by
      have ha : HasDerivAt (fun x ↦ (-2 - δ₁ - δ₂ * s * (s - 1)) * x +
          (δ₁ + δ₂ * (s - 1)) * x ^ 2)
          ((-2 - δ₁ - δ₂ * s * (s - 1)) * 1 + (δ₁ + δ₂ * (s - 1)) * ((2 : ℕ) * t ^ (2 - 1))) t :=
        ((hasDerivAt_id t).const_mul _).add ((hasDerivAt_pow 2 t).const_mul _)
      convert ha.const_mul (1 / (2 * δ₂)) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hd2 : ∀ t ∈ uIcc s 1,
        HasDerivAt (fun x ↦ (1 / (2 * δ₂)) *
            ((-2 - δ₁ - s * δ₂ * (1 + s)) * x + (δ₁ + s * δ₂) * x ^ 2))
          ((1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * t) - s * δ₂ * (1 + s - 2 * t))) t := fun t _ ↦ by
      have ha : HasDerivAt (fun x ↦ (-2 - δ₁ - s * δ₂ * (1 + s)) * x + (δ₁ + s * δ₂) * x ^ 2)
          ((-2 - δ₁ - s * δ₂ * (1 + s)) * 1 + (δ₁ + s * δ₂) * ((2 : ℕ) * t ^ (2 - 1))) t :=
        ((hasDerivAt_id t).const_mul _).add ((hasDerivAt_pow 2 t).const_mul _)
      convert ha.const_mul (1 / (2 * δ₂)) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hc1 : Continuous fun t ↦
        (1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * t) - δ₂ * (s - 1) * (s - 2 * t)) := by fun_prop
    have hc2 : Continuous fun t ↦
        (1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * t) - s * δ₂ * (1 + s - 2 * t)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable _ _)]
    field_simp; ring
  · have hP : IsPeriodicNonResonant M := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [hM]
      · exact hNR.2 k (Nat.pos_of_ne_zero hk0)
    have h_decomp : ∀ t : ℝ,
        greenFun M δ₁ δ₂ t s = greenFun M 0 δ₂ t s + δ₁ * omega1 M t / (M - δ₂) := fun t ↦
      greenFun_eq_add_omega1 hM δ₁ δ₂ t s
    simp_rw [h_decomp]
    have hint0 : IntervalIntegrable (fun t ↦ greenFun M 0 δ₂ t s) MeasureTheory.volume 0 1 :=
      (continuous_greenFun_left M 0 δ₂ s).intervalIntegrable _ _
    have hint1 : IntervalIntegrable (fun t ↦ δ₁ * omega1 M t / (M - δ₂))
        MeasureTheory.volume 0 1 := by
      have hcont : Continuous (omega1 M) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_omega1 hM t).continuousAt
      exact ((continuous_const.mul hcont).div_const _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint0 hint1]
    have hzero1 : (∫ t in (0 : ℝ)..1, δ₁ * omega1 M t / (M - δ₂)) = 0 := by
      have : (fun t ↦ δ₁ * omega1 M t / (M - δ₂)) = fun t ↦ (δ₁ / (M - δ₂)) * omega1 M t := by
        ext t; ring
      rw [this, intervalIntegral.integral_const_mul, integral_omega1_eq_zero, mul_zero]
    rw [hzero1, add_zero]
    have hcont2 : Continuous (omega2 M) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_omega2 hM t).continuousAt
    rcases lt_or_gt_of_ne hM with hneg | hpos
    · have hm : 0 < Real.sqrt (-M) := Real.sqrt_pos.mpr (by linarith)
      have hsq : Real.sqrt (-M) ^ 2 = -M := Real.sq_sqrt (by linarith)
      simp_rw [greenFun_of_neg hneg, greenFunNeg_zero_eq, ← omega2_of_neg hneg]
      have hintP : IntervalIntegrable (fun t ↦ periodicGreenFunNeg (Real.sqrt (-M)) t s)
          MeasureTheory.volume 0 1 := by
        have hc : Continuous (fun t ↦ periodicGreenFunNeg (Real.sqrt (-M)) t s) := by
          have h := continuous_greenFun_left (-(Real.sqrt (-M) ^ 2)) 0 0 s
          simpa [greenFun_of_neg_sq hm, greenFunNeg_zero_eq] using h
        exact hc.intervalIntegrable _ _
      have hintW : IntervalIntegrable
          (fun t ↦ δ₂ / (-Real.sqrt (-M) ^ 2 - δ₂) * omega2 M t) MeasureTheory.volume 0 1 :=
        (hcont2.const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hintP hintW]
      rw [integral_periodicGreenFunNeg_t hm hs, intervalIntegral.integral_const_mul,
        integral_omega2_eq_inv hP, hsq]
      field_simp; ring
    · have hm : 0 < Real.sqrt M := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hpos.le
      have hsin : Real.sin (Real.sqrt M / 2) ≠ 0 := by
        apply sin_half_ne_zero_of_isNonResonant hm
        rwa [hsq]
      simp_rw [greenFun_of_pos hpos, greenFunPos_zero_eq, ← omega2_of_pos hpos]
      have hintP : IntervalIntegrable (fun t ↦ periodicGreenFunPos (Real.sqrt M) t s)
          MeasureTheory.volume 0 1 := by
        have hc : Continuous (fun t ↦ periodicGreenFunPos (Real.sqrt M) t s) := by
          have h := continuous_greenFun_left (Real.sqrt M ^ 2) 0 0 s
          simpa [greenFun_of_sq_pos hm, greenFunPos_zero_eq] using h
        exact hc.intervalIntegrable _ _
      have hintW : IntervalIntegrable
          (fun t ↦ δ₂ / (Real.sqrt M ^ 2 - δ₂) * omega2 M t) MeasureTheory.volume 0 1 :=
        (hcont2.const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hintP hintW]
      rw [integral_periodicGreenFunPos_t hm hsin hs, intervalIntegral.integral_const_mul,
        integral_omega2_eq_inv hP, hsq]
      field_simp; ring

/-! ### 5. Constant-Sign Boundary Threshold Functions `f(M)`, `g(M)`, and `k(M)` -/

/-- Upper threshold `f(M)` for strict negativity of `G_{M, 0, δ₂}` when `δ₂ > M`:
`m² / (1 - cos(m/2))` for `M = m² > 0`, and `2 m² e^{m/2} / (1 + e^m - 2 e^{m/2})` for
`M = -m² < 0`. -/
noncomputable def negUpperBound (M : ℝ) : ℝ :=
  if 0 < M then
    Real.sqrt M ^ 2 / (1 - Real.cos (Real.sqrt M / 2))
  else if M < 0 then
    2 * Real.sqrt (-M) ^ 2 * Real.exp (Real.sqrt (-M) / 2) /
      (1 + Real.exp (Real.sqrt (-M)) - 2 * Real.exp (Real.sqrt (-M) / 2))
  else 8

/-- Defining equality for `negUpperBound`. -/
theorem negUpperBound_def (M : ℝ) :
    negUpperBound M =
      if 0 < M then
        Real.sqrt M ^ 2 / (1 - Real.cos (Real.sqrt M / 2))
      else if M < 0 then
        2 * Real.sqrt (-M) ^ 2 * Real.exp (Real.sqrt (-M) / 2) /
          (1 + Real.exp (Real.sqrt (-M)) - 2 * Real.exp (Real.sqrt (-M) / 2))
      else 8 := by
  unfold negUpperBound; rfl

@[simp, grind =]
theorem negUpperBound_of_sq_pos {m : ℝ} (hm : 0 < m) :
    negUpperBound (m ^ 2) = m ^ 2 / (1 - Real.cos (m / 2)) := by
  have hpos : 0 < m ^ 2 := sq_pos_of_pos hm
  rw [negUpperBound_def]; split_ifs
  rw [Real.sqrt_sq hm.le]

@[simp, grind =]
theorem negUpperBound_of_neg_sq {m : ℝ} (hm : 0 < m) :
    negUpperBound (-(m ^ 2)) =
      2 * m ^ 2 * Real.exp (m / 2) / (1 + Real.exp m - 2 * Real.exp (m / 2)) := by
  have hneg : -(m ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hm)
  rw [negUpperBound_def]; split_ifs with h1
  · linarith
  · rw [neg_neg, Real.sqrt_sq hm.le]

/-- Lower threshold `g(M)` (`\eqref{e-g(m)}`) for strict positivity of `G_{M, 0, δ₂}` when
`δ₂ < M`: `-m² cos(m/2) / (1 - cos(m/2))` for `M = m² > 0`, and
`-m² cosh(m/2) / (cosh(m/2) - 1)` for `M = -m² < 0`. -/
noncomputable def posLowerBound (M : ℝ) : ℝ :=
  if 0 < M then
    -(Real.sqrt M ^ 2 * Real.cos (Real.sqrt M / 2)) / (1 - Real.cos (Real.sqrt M / 2))
  else if M < 0 then
    -(Real.sqrt (-M) ^ 2 * Real.cosh (Real.sqrt (-M) / 2)) /
      (Real.cosh (Real.sqrt (-M) / 2) - 1)
  else -8

/-- Defining equality for `posLowerBound`. -/
theorem posLowerBound_def (M : ℝ) :
    posLowerBound M =
      if 0 < M then
        -(Real.sqrt M ^ 2 * Real.cos (Real.sqrt M / 2)) / (1 - Real.cos (Real.sqrt M / 2))
      else if M < 0 then
        -(Real.sqrt (-M) ^ 2 * Real.cosh (Real.sqrt (-M) / 2)) /
          (Real.cosh (Real.sqrt (-M) / 2) - 1)
      else -8 := by
  unfold posLowerBound; rfl

@[simp, grind =]
theorem posLowerBound_of_sq_pos {m : ℝ} (hm : 0 < m) :
    posLowerBound (m ^ 2) = -(m ^ 2 * Real.cos (m / 2)) / (1 - Real.cos (m / 2)) := by
  have hpos : 0 < m ^ 2 := sq_pos_of_pos hm
  rw [posLowerBound_def]; split_ifs
  rw [Real.sqrt_sq hm.le]

@[simp, grind =]
theorem posLowerBound_of_neg_sq {m : ℝ} (hm : 0 < m) :
    posLowerBound (-(m ^ 2)) = -(m ^ 2 * Real.cosh (m / 2)) / (Real.cosh (m / 2) - 1) := by
  have hneg : -(m ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hm)
  rw [posLowerBound_def]; split_ifs with h1
  · linarith
  · rw [neg_neg, Real.sqrt_sq hm.le]

/-- Regime-splitting threshold `k(M)` (`\eqref{e-k(M)}`) for positivity of `G_{M, δ₁, δ₂}`:
`-m² cot²(m/2)` for `M = m² > 0`, and `-m² coth²(m/2)` for `M = -m² < 0`. -/
noncomputable def posSplitBound (M : ℝ) : ℝ :=
  if 0 < M then
    -(Real.sqrt M ^ 2 * (Real.cos (Real.sqrt M / 2) / Real.sin (Real.sqrt M / 2)) ^ 2)
  else if M < 0 then
    -(Real.sqrt (-M) ^ 2 *
      (Real.cosh (Real.sqrt (-M) / 2) / Real.sinh (Real.sqrt (-M) / 2)) ^ 2)
  else -4

/-- Defining equality for `posSplitBound`. -/
theorem posSplitBound_def (M : ℝ) :
    posSplitBound M =
      if 0 < M then
        -(Real.sqrt M ^ 2 * (Real.cos (Real.sqrt M / 2) / Real.sin (Real.sqrt M / 2)) ^ 2)
      else if M < 0 then
        -(Real.sqrt (-M) ^ 2 *
          (Real.cosh (Real.sqrt (-M) / 2) / Real.sinh (Real.sqrt (-M) / 2)) ^ 2)
      else -4 := by
  unfold posSplitBound; rfl

@[simp, grind =]
theorem posSplitBound_of_sq_pos {m : ℝ} (hm : 0 < m) :
    posSplitBound (m ^ 2) = -(m ^ 2 * (Real.cos (m / 2) / Real.sin (m / 2)) ^ 2) := by
  have hpos : 0 < m ^ 2 := sq_pos_of_pos hm
  rw [posSplitBound_def]; split_ifs
  rw [Real.sqrt_sq hm.le]

@[simp, grind =]
theorem posSplitBound_of_neg_sq {m : ℝ} (hm : 0 < m) :
    posSplitBound (-(m ^ 2)) = -(m ^ 2 * (Real.cosh (m / 2) / Real.sinh (m / 2)) ^ 2) := by
  have hneg : -(m ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hm)
  rw [posSplitBound_def]; split_ifs with h1
  · linarith
  · rw [neg_neg, Real.sqrt_sq hm.le]

/-- Ordering `g(M) < k(M) < M` for every nonzero `M < π²` (Section 5.3). -/
theorem posLowerBound_lt_posSplitBound {M : ℝ} (hM : M < Real.pi ^ 2) (hM0 : M ≠ 0) :
    posLowerBound M < posSplitBound M ∧ posSplitBound M < M := by
  rcases lt_or_gt_of_ne hM0 with hneg | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : m ^ 2 = -M := Real.sq_sqrt (by linarith)
    have hM_eq : M = -(m ^ 2) := by linarith
    rw [hM_eq, posLowerBound_of_neg_sq hm, posSplitBound_of_neg_sq hm]
    have hch : 1 < Real.cosh (m / 2) := Real.one_lt_cosh.mpr (by linarith)
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    have hid : Real.cosh (m / 2) ^ 2 - Real.sinh (m / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (m / 2)
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    constructor
    · have hsub : 0 < Real.cosh (m / 2) - 1 := by linarith
      have hsh2_pos : 0 < Real.sinh (m / 2) ^ 2 := sq_pos_of_pos hsh
      rw [div_pow, mul_div_assoc', neg_div, neg_lt_neg_iff,
        div_lt_div_iff₀ hsh2_pos hsub]
      have hdiff : Real.cosh (m / 2) * (Real.cosh (m / 2) - 1) < Real.sinh (m / 2) ^ 2 := by
        nlinarith
      have hpos_prod : 0 < m ^ 2 * Real.cosh (m / 2) := by positivity
      nlinarith
    · have h1 : 1 < Real.cosh (m / 2) / Real.sinh (m / 2) := by
        rw [one_lt_div hsh]
        nlinarith [Real.cosh_sq_sub_sinh_sq (m / 2)]
      rw [neg_lt_neg_iff, lt_mul_iff_one_lt_right hm2]
      exact one_lt_pow₀ h1 two_ne_zero
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hcos : 0 < Real.cos (m / 2) := cos_half_pos_of_lt_pi hm hmpi
    have hcos1 : Real.cos (m / 2) < 1 := by
      have h1 : Real.sin (m / 2) ^ 2 + Real.cos (m / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (m / 2)
      have h2 : 0 < Real.sin (m / 2) ^ 2 := sq_pos_of_pos hsin
      nlinarith
    rw [← hsq, posLowerBound_of_sq_pos hm, posSplitBound_of_sq_pos hm]
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    have hid : Real.sin (m / 2) ^ 2 + Real.cos (m / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (m / 2)
    constructor
    · have hsub : 0 < 1 - Real.cos (m / 2) := by linarith
      have hsin2_pos : 0 < Real.sin (m / 2) ^ 2 := sq_pos_of_pos hsin
      rw [div_pow, mul_div_assoc', neg_div, neg_lt_neg_iff,
        div_lt_div_iff₀ hsin2_pos hsub]
      have hdiff : Real.cos (m / 2) * (1 - Real.cos (m / 2)) < Real.sin (m / 2) ^ 2 := by
        nlinarith [sq_nonneg (1 - Real.cos (m / 2))]
      have hpos_prod : 0 < m ^ 2 * Real.cos (m / 2) := by positivity
      nlinarith
    · rw [neg_lt_iff_pos_add]
      positivity

end Papers.arxiv_2201_09843
