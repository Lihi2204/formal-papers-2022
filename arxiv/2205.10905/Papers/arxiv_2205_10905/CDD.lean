module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v2), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Massless and Massive CDD Factors for Integrable $T\bar{T}$ Deformations

This module formalizes the massive and massless CDD scattering factors, their fundamental
building blocks $T_\beta$ and $F_\gamma$, logarithmic-derivative kernels, convergent exponential
series expansions, and real kernel integrals from Sections 2 and 3 of Ahn and LeClair,
*On the classification of UV completions of integrable $T \bar{T}$ deformations of CFT*,
arXiv:2205.10905 (v2).

## Main results

* Massive CDD factors (`massiveCDD`) satisfy unitarity (`massiveCDD_unitarity`) and crossing
  symmetry when all spins $s$ are odd (`massiveCDD_crossing`).
* Massless left-right and right-left CDD factors (`masslessSRL`, `masslessSLR`, and infinite-sum
  variants `masslessSRLTsum`, `masslessSLRTsum`) satisfy crossing (`masslessSLR_mul_sRL_neg`) and
  unitarity when all spins are odd (`masslessSRL_unitarity`, `masslessSLR_unitarity`), while
  even spins break unitarity (`masslessSRL_even_not_unitary`).
* Fundamental CDD blocks (`cddT`, `cddF`) admit rational factorizations (`cddT_eq_rational`,
  `prod_cddT_eq`), conjugate-pair factorization (`cddT_conj_pair_eq_cddF`), explicit logarithmic
  derivatives (`cddT_logDeriv`, `cddF_logDeriv`), and power-series coefficient matching
  (`inv_cosh_eq_tsum`, `sum_inv_cosh_eq_tsum`, `cdd_coeff_matching`).
* Real TBA kernels (`kernelT`, `kernelF`) are integrable on $\mathbb{R}$ (`integrable_kernelT`,
  `integrable_kernelF`) with explicit integrals `integral_kernelT` and `integral_kernelF`,
  recovering $1$ on $(0, 1)$, $-1$ on $(-1, 0)$, and $-1$ at $\gamma = 3/2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

open Filter
open scoped Topology

/-! ### Section 2: Massive and Massless Exponential CDD Factors -/

/-- Massive CDD factor `S^{cdd}(θ) = exp(i ∑_{s ∈ S} g_s sinh(s θ))` (eq. (541)). -/
def massiveCDD (S : Finset ℕ) (g : ℕ → ℂ) (θ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ s ∈ S, g s * Complex.sinh ((s : ℂ) * θ))

theorem massiveCDD_def :
    massiveCDD = fun (S : Finset ℕ) (g : ℕ → ℂ) (θ : ℂ) ↦
      Complex.exp (Complex.I * ∑ s ∈ S, g s * Complex.sinh ((s : ℂ) * θ)) := (rfl)

@[simp]
theorem massiveCDD_apply (S : Finset ℕ) (g : ℕ → ℂ) (θ : ℂ) :
    massiveCDD S g θ =
      Complex.exp (Complex.I * ∑ s ∈ S, g s * Complex.sinh ((s : ℂ) * θ)) := (rfl)

private lemma exp_nat_mul_I_mul_pi {s : ℕ} (hs : Odd s) :
    Complex.exp ((s : ℂ) * (Complex.I * Real.pi)) = -1 := by
  obtain ⟨k, rfl⟩ := hs
  have harg : ((2 * k + 1 : ℕ) : ℂ) * (Complex.I * Real.pi) =
      (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

private lemma sinh_odd_mul_I_pi_sub {s : ℕ} (hs : Odd s) (θ : ℂ) :
    Complex.sinh ((s : ℂ) * (Complex.I * Real.pi - θ)) = Complex.sinh ((s : ℂ) * θ) := by
  obtain ⟨k, rfl⟩ := hs
  have harg : ((2 * k + 1 : ℕ) : ℂ) * (Complex.I * Real.pi - θ) =
      (-(((2 * k + 1 : ℕ) : ℂ) * θ) + Real.pi * Complex.I) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.sinh_periodic.nat_mul k, Complex.sinh_add_pi_mul_I, Complex.sinh_neg, neg_neg]

/-- Unitarity of the massive CDD factor (eq. (552)): `S^{cdd}(θ) S^{cdd}(-θ) = 1`. -/
theorem massiveCDD_unitarity (S : Finset ℕ) (g : ℕ → ℂ) (θ : ℂ) :
    massiveCDD S g θ * massiveCDD S g (-θ) = 1 := by
  simp only [massiveCDD_apply, ← Complex.exp_add, mul_neg, Complex.sinh_neg,
    ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ s ∈ S, (g s * Complex.sinh ((s : ℂ) * θ) +
      -(g s * Complex.sinh ((s : ℂ) * θ))) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ add_neg_cancel _
  rw [hsum, mul_zero, Complex.exp_zero]

/-- Crossing symmetry of the massive CDD factor (eq. (552)) when all spins in `S` are odd:
`S^{cdd}(iπ - θ) = S^{cdd}(θ)`. -/
theorem massiveCDD_crossing (S : Finset ℕ) (hS : ∀ s ∈ S, Odd s) (g : ℕ → ℂ) (θ : ℂ) :
    massiveCDD S g (Complex.I * Real.pi - θ) = massiveCDD S g θ := by
  simp only [massiveCDD_apply]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [sinh_odd_mul_I_pi_sub (hS s hs)]

/-- Massless right-left CDD factor `S^{RL}(θ) = exp(i ∑_{s ∈ S} ghat_s e^{sθ} / 2)` (eq. (632)). -/
def masslessSRL (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ)) / 2)

theorem masslessSRL_def :
    masslessSRL = fun (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) ↦
      Complex.exp (Complex.I * (∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ)) / 2) := (rfl)

@[simp]
theorem masslessSRL_apply (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSRL S ghat θ =
      Complex.exp (Complex.I * (∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ)) / 2) := (rfl)

/-- Massless left-right CDD factor `S^{LR}(θ) = exp(-i ∑_{s ∈ S} ghat_s e^{-sθ} / 2)` (eq. (633)).
-/
def masslessSLR (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2)

theorem masslessSLR_def :
    masslessSLR = fun (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) ↦
      Complex.exp (-Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2) := (rfl)

@[simp]
theorem masslessSLR_apply (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSLR S ghat θ =
      Complex.exp (-Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2) := (rfl)

/-- Massless crossing identity (eq. (649)): `S^{LR}(θ) S^{RL}(-θ) = 1`. -/
theorem masslessSLR_mul_sRL_neg (S : Finset ℕ) (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSLR S ghat θ * masslessSRL S ghat (-θ) = 1 := by
  simp only [masslessSLR_apply, masslessSRL_apply, ← Complex.exp_add, mul_neg, neg_mul]
  have hzero : -(Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-((s : ℂ) * θ)))) / 2 +
      Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-((s : ℂ) * θ))) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma exp_odd_mul_add_I_pi {s : ℕ} (hs : Odd s) (θ : ℂ) :
    Complex.exp ((s : ℂ) * (θ + Complex.I * Real.pi)) = -Complex.exp ((s : ℂ) * θ) := by
  rw [mul_add, Complex.exp_add, exp_nat_mul_I_mul_pi hs, mul_neg_one]

private lemma exp_neg_odd_mul_add_I_pi {s : ℕ} (hs : Odd s) (θ : ℂ) :
    Complex.exp (-(s : ℂ) * (θ + Complex.I * Real.pi)) = -Complex.exp (-(s : ℂ) * θ) := by
  have h : -(s : ℂ) * (θ + Complex.I * Real.pi) =
      -(s : ℂ) * θ - (s : ℂ) * (Complex.I * Real.pi) := by ring
  rw [h, Complex.exp_sub, exp_nat_mul_I_mul_pi hs, div_neg, div_one]

/-- Massless right-left unitarity (eq. (648)) when all spins in `S` are odd:
`S^{RL}(θ) S^{RL}(θ + iπ) = 1`. -/
theorem masslessSRL_unitarity (S : Finset ℕ) (hS : ∀ s ∈ S, Odd s) (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSRL S ghat θ * masslessSRL S ghat (θ + Complex.I * Real.pi) = 1 := by
  simp only [masslessSRL_apply, ← Complex.exp_add]
  have hsum : ∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * (θ + Complex.I * Real.pi)) =
      -∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [exp_odd_mul_add_I_pi (hS s hs), mul_neg]
  rw [hsum]
  have hzero : Complex.I * (∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ)) / 2 +
      Complex.I * (-∑ s ∈ S, ghat s * Complex.exp ((s : ℂ) * θ)) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Massless left-right unitarity (eq. (648)) when all spins in `S` are odd:
`S^{LR}(θ) S^{LR}(θ + iπ) = 1`. -/
theorem masslessSLR_unitarity (S : Finset ℕ) (hS : ∀ s ∈ S, Odd s) (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSLR S ghat θ * masslessSLR S ghat (θ + Complex.I * Real.pi) = 1 := by
  simp only [masslessSLR_apply, ← Complex.exp_add]
  have hsum : ∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * (θ + Complex.I * Real.pi)) =
      -∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [exp_neg_odd_mul_add_I_pi (hS s hs), mul_neg]
  rw [hsum]
  have hzero : -Complex.I * (∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2 +
      -Complex.I * (-∑ s ∈ S, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Infinite-sum massless right-left CDD factor (eq. (632)). -/
def masslessSRLTsum (ghat : ℕ → ℂ) (θ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ)) / 2)

theorem masslessSRLTsum_def :
    masslessSRLTsum = fun ghat θ ↦
      Complex.exp (Complex.I * (∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ)) / 2) := (rfl)

@[simp]
theorem masslessSRLTsum_apply (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSRLTsum ghat θ =
      Complex.exp (Complex.I * (∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ)) / 2) := (rfl)

/-- Infinite-sum massless left-right CDD factor (eq. (633)). -/
def masslessSLRTsum (ghat : ℕ → ℂ) (θ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2)

theorem masslessSLRTsum_def :
    masslessSLRTsum = fun ghat θ ↦
      Complex.exp (-Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2) := (rfl)

@[simp]
theorem masslessSLRTsum_apply (ghat : ℕ → ℂ) (θ : ℂ) :
    masslessSLRTsum ghat θ =
      Complex.exp (-Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2) := (rfl)

theorem masslessSRLTsum_eq_masslessSRL (S : Finset ℕ) (ghat : ℕ → ℂ)
    (hsupp : ∀ s ∉ S, ghat s = 0) (θ : ℂ) :
    masslessSRLTsum ghat θ = masslessSRL S ghat θ := by
  simp only [masslessSRLTsum_apply, masslessSRL_apply]
  rw [tsum_eq_sum (s := S) fun s hs ↦ by rw [hsupp s hs, zero_mul]]

theorem masslessSLRTsum_eq_masslessSLR (S : Finset ℕ) (ghat : ℕ → ℂ)
    (hsupp : ∀ s ∉ S, ghat s = 0) (θ : ℂ) :
    masslessSLRTsum ghat θ = masslessSLR S ghat θ := by
  simp only [masslessSLRTsum_apply, masslessSLR_apply]
  rw [tsum_eq_sum (s := S) fun s hs ↦ by rw [hsupp s hs, zero_mul]]

/-- Infinite-sum massless crossing identity (eq. (649)) for summable couplings. -/
theorem masslessSLRTsum_mul_sRLTsum_neg (ghat : ℕ → ℂ) (θ : ℂ)
    (hs : Summable fun s : ℕ ↦ ghat s * Complex.exp (-(s : ℂ) * θ)) :
    masslessSLRTsum ghat θ * masslessSRLTsum ghat (-θ) = 1 ∧
      HasSum (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * (-θ)))
        (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) := by
  have hsum : HasSum (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * (-θ)))
      (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) := by
    simpa only [mul_neg, neg_mul] using hs.hasSum
  refine ⟨?_, hsum⟩
  simp only [masslessSLRTsum_apply, masslessSRLTsum_apply, ← Complex.exp_add, hsum.tsum_eq]
  have hzero : (-Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ))) / 2 +
      Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Infinite-sum massless right-left unitarity (eq. (648)) for summable odd-spin couplings. -/
theorem masslessSRLTsum_unitarity (ghat : ℕ → ℂ) (hodd : ∀ s, ghat s ≠ 0 → Odd s) (θ : ℂ)
    (hs : Summable fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * θ)) :
    masslessSRLTsum ghat θ * masslessSRLTsum ghat (θ + Complex.I * Real.pi) = 1 ∧
      HasSum (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * (θ + Complex.I * Real.pi)))
        (-(∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ))) := by
  have hfun : (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * (θ + Complex.I * Real.pi))) =
      fun s : ℕ ↦ -(ghat s * Complex.exp ((s : ℂ) * θ)) := by
    ext s
    by_cases h0 : ghat s = 0
    · simp [h0]
    · rw [exp_odd_mul_add_I_pi (hodd s h0), mul_neg]
  have hsum : HasSum (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * (θ + Complex.I * Real.pi)))
      (-(∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ))) := by
    rw [hfun]
    exact hs.hasSum.neg
  refine ⟨?_, hsum⟩
  simp only [masslessSRLTsum_apply, ← Complex.exp_add, hsum.tsum_eq]
  have hzero : Complex.I * (∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ)) / 2 +
      Complex.I * -(∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * θ)) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Infinite-sum massless left-right unitarity (eq. (648)) for summable odd-spin couplings. -/
theorem masslessSLRTsum_unitarity (ghat : ℕ → ℂ) (hodd : ∀ s, ghat s ≠ 0 → Odd s) (θ : ℂ)
    (hs : Summable fun s : ℕ ↦ ghat s * Complex.exp (-(s : ℂ) * θ)) :
    masslessSLRTsum ghat θ * masslessSLRTsum ghat (θ + Complex.I * Real.pi) = 1 ∧
      HasSum (fun s : ℕ ↦ ghat s * Complex.exp (-(s : ℂ) * (θ + Complex.I * Real.pi)))
        (-(∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ))) := by
  have hfun : (fun s : ℕ ↦ ghat s * Complex.exp (-(s : ℂ) * (θ + Complex.I * Real.pi))) =
      fun s : ℕ ↦ -(ghat s * Complex.exp (-(s : ℂ) * θ)) := by
    ext s
    by_cases h0 : ghat s = 0
    · simp [h0]
    · rw [exp_neg_odd_mul_add_I_pi (hodd s h0), mul_neg]
  have hsum : HasSum (fun s : ℕ ↦ ghat s * Complex.exp (-(s : ℂ) * (θ + Complex.I * Real.pi)))
      (-(∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ))) := by
    rw [hfun]
    exact hs.hasSum.neg
  refine ⟨?_, hsum⟩
  simp only [masslessSLRTsum_apply, ← Complex.exp_add, hsum.tsum_eq]
  have hzero : -Complex.I * (∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2 +
      -Complex.I * -(∑' s : ℕ, ghat s * Complex.exp (-(s : ℂ) * θ)) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Counterexample clarifying that eqs. (632)–(633) require odd spins as in eqs. (380) and (748):
for `S = {2}` and `ghat 2 = 1`, `S^{RL}(0) S^{RL}(iπ) = exp(i) ≠ 1`. -/
theorem masslessSRL_even_not_unitary (ghat : ℕ → ℂ) (h2 : ghat 2 = 1) :
    masslessSRL {2} ghat 0 * masslessSRL {2} ghat (0 + Complex.I * Real.pi) ≠ 1 := by
  simp only [masslessSRL_apply, Finset.sum_singleton, h2, one_mul, Nat.cast_ofNat, mul_zero,
    Complex.exp_zero, zero_add]
  have hexp : Complex.exp ((2 : ℂ) * (Complex.I * Real.pi)) = 1 := by
    rw [show (2 : ℂ) * (Complex.I * Real.pi) = (1 : ℕ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  rw [hexp, ← Complex.exp_add, show Complex.I * 1 / 2 + Complex.I * 1 / 2 = Complex.I by ring]
  intro h
  have hre := congr_arg Complex.re h
  rw [show Complex.I = ((1 : ℝ) : ℂ) * Complex.I by simp, Complex.exp_ofReal_mul_I_re,
    Complex.one_re] at hre
  linarith [Real.cos_one_le]

/-! ### Section 3: Fundamental Massless CDD Blocks `cddT` and `cddF` -/

/-- Fundamental massless CDD block `T_β(θ) = -tanh((θ - β - iπ / 2) / 2)` (eq. (785)). -/
def cddT (β θ : ℂ) : ℂ :=
  -Complex.tanh ((θ - β - Complex.I * Real.pi / 2) / 2)

theorem cddT_def :
    cddT = fun β θ ↦ -Complex.tanh ((θ - β - Complex.I * Real.pi / 2) / 2) := (rfl)

@[simp]
theorem cddT_apply (β θ : ℂ) :
    cddT β θ = -Complex.tanh ((θ - β - Complex.I * Real.pi / 2) / 2) := (rfl)

private lemma exp_two_mul_cddT_arg (β θ : ℂ) :
    Complex.exp (2 * ((θ - β - Complex.I * Real.pi / 2) / 2)) =
      Complex.exp θ / (Complex.I * Complex.exp β) := by
  rw [mul_div_cancel₀ _ two_ne_zero]
  have harg : θ - β - Complex.I * Real.pi / 2 = θ + (-β) + (-(Real.pi / 2 * Complex.I)) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.exp_ne_zero β, Complex.I_ne_zero]

private lemma cosh_cddT_arg_mul (β θ : ℂ) :
    2 * Complex.exp ((θ - β - Complex.I * Real.pi / 2) / 2) * (Complex.I * Complex.exp β) *
      Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) =
      Complex.I * Complex.exp β + Complex.exp θ := by
  set w := (θ - β - Complex.I * Real.pi / 2) / 2
  calc
    2 * Complex.exp w * (Complex.I * Complex.exp β) * Complex.cosh w
      = (Complex.exp w * Complex.exp w + Complex.exp w * Complex.exp (-w)) *
          (Complex.I * Complex.exp β) := by
        rw [Complex.cosh]; ring
    _ = (Complex.exp (2 * w) + 1) * (Complex.I * Complex.exp β) := by
        rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]
    _ = Complex.I * Complex.exp β + Complex.exp θ := by
        rw [exp_two_mul_cddT_arg]
        field_simp [Complex.exp_ne_zero β, Complex.I_ne_zero]
        ring

private lemma neg_sinh_cddT_arg_mul (β θ : ℂ) :
    2 * Complex.exp ((θ - β - Complex.I * Real.pi / 2) / 2) * (Complex.I * Complex.exp β) *
      (-Complex.sinh ((θ - β - Complex.I * Real.pi / 2) / 2)) =
      Complex.I * Complex.exp β - Complex.exp θ := by
  set w := (θ - β - Complex.I * Real.pi / 2) / 2
  calc
    2 * Complex.exp w * (Complex.I * Complex.exp β) * (-Complex.sinh w)
      = (Complex.exp w * Complex.exp (-w) - Complex.exp w * Complex.exp w) *
          (Complex.I * Complex.exp β) := by
        rw [Complex.sinh]; ring
    _ = (1 - Complex.exp (2 * w)) * (Complex.I * Complex.exp β) := by
        rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]
    _ = Complex.I * Complex.exp β - Complex.exp θ := by
        rw [exp_two_mul_cddT_arg]
        field_simp [Complex.exp_ne_zero β, Complex.I_ne_zero]

theorem cosh_cddT_arg_ne_zero_iff (β θ : ℂ) :
    Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) ≠ 0 ↔
      Complex.I * Complex.exp β + Complex.exp θ ≠ 0 := by
  have h := cosh_cddT_arg_mul β θ
  have hpre : 2 * Complex.exp ((θ - β - Complex.I * Real.pi / 2) / 2) *
      (Complex.I * Complex.exp β) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
  rw [← h, mul_ne_zero_iff]
  exact ⟨fun hc ↦ ⟨hpre, hc⟩, fun ⟨_, hc⟩ ↦ hc⟩

/-- Rational representation of `cddT β θ` (eqs. (733), (785), (791)). -/
theorem cddT_eq_rational (β θ : ℂ)
    (hcosh : Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) ≠ 0)
    (hden : Complex.I * Complex.exp β + Complex.exp θ ≠ 0) :
    cddT β θ = (Complex.I * Complex.exp β - Complex.exp θ) /
      (Complex.I * Complex.exp β + Complex.exp θ) := by
  set w := (θ - β - Complex.I * Real.pi / 2) / 2
  set c := 2 * Complex.exp w * (Complex.I * Complex.exp β)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
  rw [cddT_apply, Complex.tanh_eq_sinh_div_cosh, ← neg_div, div_eq_div_iff hcosh hden]
  have h1 := cosh_cddT_arg_mul β θ
  have h2 := neg_sinh_cddT_arg_mul β θ
  apply mul_left_cancel₀ hc
  calc
    c * (-Complex.sinh w * (Complex.I * Complex.exp β + Complex.exp θ))
      = c * (-Complex.sinh w) * (Complex.I * Complex.exp β + Complex.exp θ) := by ring
    _ = (Complex.I * Complex.exp β - Complex.exp θ) * (c * Complex.cosh w) := by rw [h2, h1]
    _ = c * ((Complex.I * Complex.exp β - Complex.exp θ) * Complex.cosh w) := by ring

/-- Rational factorization of a product of `cddT` blocks (eqs. (733), (780), (791)). -/
theorem prod_cddT_eq {ι : Type*} (s : Finset ι) (β μ : ι → ℂ) (m₁ m₂ θ : ℂ)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hμ : ∀ j ∈ s, μ j / (m₁ * m₂) = Complex.exp (β j))
    (hden : ∀ j ∈ s, Complex.I * μ j + m₁ * m₂ * Complex.exp θ ≠ 0) :
    ∏ j ∈ s, cddT (β j) θ =
      ∏ j ∈ s, (Complex.I * μ j - m₁ * m₂ * Complex.exp θ) /
        (Complex.I * μ j + m₁ * m₂ * Complex.exp θ) := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hm : m₁ * m₂ ≠ 0 := mul_ne_zero hm₁ hm₂
  have hμ_eq : μ j = m₁ * m₂ * Complex.exp (β j) := by
    rw [← hμ j hj, mul_div_cancel₀ _ hm]
  have hden_j : Complex.I * Complex.exp (β j) + Complex.exp θ ≠ 0 := by
    intro h0
    apply hden j hj
    rw [hμ_eq]
    calc
      Complex.I * (m₁ * m₂ * Complex.exp (β j)) + m₁ * m₂ * Complex.exp θ
        = m₁ * m₂ * (Complex.I * Complex.exp (β j) + Complex.exp θ) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hcosh_j : Complex.cosh ((θ - β j - Complex.I * Real.pi / 2) / 2) ≠ 0 :=
    (cosh_cddT_arg_ne_zero_iff (β j) θ).2 hden_j
  rw [cddT_eq_rational (β j) θ hcosh_j hden_j, hμ_eq]
  have hnum : Complex.I * (m₁ * m₂ * Complex.exp (β j)) - m₁ * m₂ * Complex.exp θ =
      m₁ * m₂ * (Complex.I * Complex.exp (β j) - Complex.exp θ) := by ring
  have hden' : Complex.I * (m₁ * m₂ * Complex.exp (β j)) + m₁ * m₂ * Complex.exp θ =
      m₁ * m₂ * (Complex.I * Complex.exp (β j) + Complex.exp θ) := by ring
  rw [hnum, hden', mul_div_mul_left _ _ hm]

/-- Derivative of `cddT β` away from poles of `tanh`. -/
theorem hasDerivAt_cddT (β θ : ℂ)
    (hcosh : Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) ≠ 0) :
    HasDerivAt (cddT β)
      (-(1 / (2 * Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) ^ 2))) θ := by
  have hw : HasDerivAt (fun z : ℂ ↦ (z - β - Complex.I * Real.pi / 2) / 2) (1 / 2) θ := by
    simpa using (((hasDerivAt_id θ).sub_const β).sub_const (Complex.I * Real.pi / 2)).div_const 2
  have hsinh : HasDerivAt (fun z ↦ Complex.sinh ((z - β - Complex.I * Real.pi / 2) / 2))
      (Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) * (1 / 2)) θ := hw.csinh
  have hcosh' : HasDerivAt (fun z ↦ Complex.cosh ((z - β - Complex.I * Real.pi / 2) / 2))
      (Complex.sinh ((θ - β - Complex.I * Real.pi / 2) / 2) * (1 / 2)) θ := hw.ccosh
  have hquot := (hsinh.div hcosh' hcosh).neg
  refine hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
  · rw [cddT_apply, Complex.tanh_eq_sinh_div_cosh]
    rfl
  · set w := (θ - β - Complex.I * Real.pi / 2) / 2
    have hsq := Complex.cosh_sq_sub_sinh_sq w
    calc
      -((Complex.cosh w * (1 / 2) * Complex.cosh w -
            Complex.sinh w * (Complex.sinh w * (1 / 2))) / Complex.cosh w ^ 2)
        = -((Complex.cosh w ^ 2 - Complex.sinh w ^ 2) / (2 * Complex.cosh w ^ 2)) := by ring
      _ = -(1 / (2 * Complex.cosh w ^ 2)) := by rw [hsq]

private lemma sinh_two_mul_cddT_arg (β θ : ℂ) :
    2 * Complex.sinh ((θ - β - Complex.I * Real.pi / 2) / 2) *
      Complex.cosh ((θ - β - Complex.I * Real.pi / 2) / 2) =
      -Complex.I * Complex.cosh (θ - β) := by
  rw [← Complex.sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hsub : θ - β - Complex.I * Real.pi / 2 =
      (θ - β) - (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [hsub, Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- Logarithmic derivative of `cddT β` (eq. (797)): `-i ∂_θ log T_β(θ) = 1 / cosh(θ - β)`. -/
theorem cddT_logDeriv (β θ : ℂ) (hcosh : Complex.cosh (θ - β) ≠ 0) :
    (-Complex.I) * (deriv (cddT β) θ / cddT β θ) = 1 / Complex.cosh (θ - β) := by
  set w := (θ - β - Complex.I * Real.pi / 2) / 2
  have hprod : 2 * Complex.sinh w * Complex.cosh w ≠ 0 := by
    rw [sinh_two_mul_cddT_arg]
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hcosh
  have hsinh_w : Complex.sinh w ≠ 0 := fun h0 ↦ hprod (by simp [h0])
  have hcosh_w : Complex.cosh w ≠ 0 := fun h0 ↦ hprod (by simp [h0])
  rw [(hasDerivAt_cddT β θ hcosh_w).deriv, cddT_apply, Complex.tanh_eq_sinh_div_cosh]
  have h1 : -(1 / (2 * Complex.cosh w ^ 2)) / -(Complex.sinh w / Complex.cosh w) =
      1 / (2 * Complex.sinh w * Complex.cosh w) := by
    field_simp [hsinh_w, hcosh_w]
  rw [h1, sinh_two_mul_cddT_arg]
  field_simp [Complex.I_ne_zero, hcosh]

/-- Logarithmic derivative of a finite product of `cddT` blocks (eq. (797)). -/
theorem prod_cddT_logDeriv {ι : Type*} (s : Finset ι) (β : ι → ℂ) (θ : ℂ)
    (hcosh : ∀ j ∈ s, Complex.cosh (θ - β j) ≠ 0) :
    (-Complex.I) *
        (deriv (fun z ↦ ∏ j ∈ s, cddT (β j) z) θ / ∏ j ∈ s, cddT (β j) θ) =
      ∑ j ∈ s, 1 / Complex.cosh (θ - β j) := by
  have hfn : (fun z ↦ ∏ j ∈ s, cddT (β j) z) = ∏ j ∈ s, fun z ↦ cddT (β j) z := by
    ext z
    simp
  have hlog : deriv (fun z ↦ ∏ j ∈ s, cddT (β j) z) θ / ∏ j ∈ s, cddT (β j) θ =
      logDeriv (∏ j ∈ s, fun z ↦ cddT (β j) z) θ := by
    rw [logDeriv_apply, hfn]
    simp
  rw [hlog, logDeriv_prod]
  · simp_rw [logDeriv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ cddT_logDeriv (β j) θ (hcosh j hj)
  · intro j hj
    set w := (θ - β j - Complex.I * Real.pi / 2) / 2
    have hprod : 2 * Complex.sinh w * Complex.cosh w ≠ 0 := by
      rw [sinh_two_mul_cddT_arg]
      exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hcosh j hj)
    have hsinh_w : Complex.sinh w ≠ 0 := fun h0 ↦ hprod (by simp [h0])
    have hcosh_w : Complex.cosh w ≠ 0 := fun h0 ↦ hprod (by simp [h0])
    rw [cddT_apply, Complex.tanh_eq_sinh_div_cosh]
    exact neg_ne_zero.2 (div_ne_zero hsinh_w hcosh_w)
  · intro j hj
    set w := (θ - β j - Complex.I * Real.pi / 2) / 2
    have hprod : 2 * Complex.sinh w * Complex.cosh w ≠ 0 := by
      rw [sinh_two_mul_cddT_arg]
      exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hcosh j hj)
    have hcosh_w : Complex.cosh w ≠ 0 := fun h0 ↦ hprod (by simp [h0])
    exact (hasDerivAt_cddT (β j) θ hcosh_w).differentiableAt

/-! ### Exponential Series Expansion and Coefficient Matching (eqs. (748)–(760)) -/

private lemma summable_inv_cosh_terms {θ β : ℂ} (h : θ.re < β.re) :
    Summable fun k : ℕ ↦
      ‖(-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β))‖ := by
  have hexp0 : 0 ≤ Real.exp (θ.re - β.re) := (Real.exp_pos _).le
  have hexp1 : Real.exp (θ.re - β.re) < 1 := Real.exp_lt_one_iff.2 (sub_lt_zero.2 h)
  have hnorm : ‖Complex.exp (θ - β) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_exp, Complex.sub_re, sq_lt_one_iff_abs_lt_one, abs_of_nonneg hexp0]
    exact hexp1
  have hgeom : Summable fun k : ℕ ↦
      ‖Complex.exp (θ - β)‖ * ‖Complex.exp (θ - β) ^ 2‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg _) hnorm).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hexp_eq : Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β)) =
      Complex.exp (θ - β) * (Complex.exp (θ - β) ^ 2) ^ k := by
    rw [← pow_mul, ← pow_succ', ← Complex.exp_nat_mul]
  rw [hexp_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow]

/-- Convergent exponential expansion of `1 / cosh(θ - β)` for `θ.re < β.re` (cf. eq. (748)). -/
theorem inv_cosh_eq_tsum {θ β : ℂ} (h : θ.re < β.re) :
    1 / Complex.cosh (θ - β) =
      2 * ∑' k : ℕ, (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β)) := by
  set u := Complex.exp (θ - β)
  have hu : ‖u‖ < 1 := by
    rw [Complex.norm_exp, Complex.sub_re, Real.exp_lt_one_iff]
    exact sub_lt_zero.2 h
  have hnorm2 : ‖-u ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg _)]
    exact hu
  have h1u2 : 1 + u ^ 2 ≠ 0 := by
    intro h0
    have hsq : u ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
    have hn : ‖u ^ 2‖ = 1 := by rw [hsq, norm_neg, norm_one]
    rw [norm_neg] at hnorm2
    linarith
  have hcosh : Complex.cosh (θ - β) = (1 + u ^ 2) / (2 * u) := by
    rw [Complex.cosh, Complex.exp_neg]
    change (u + u⁻¹) / 2 = (1 + u ^ 2) / (2 * u)
    field_simp [Complex.exp_ne_zero (θ - β)]
    ring
  rw [hcosh, one_div_div, div_eq_mul_inv, show 1 + u ^ 2 = 1 - (-u ^ 2) by ring,
    ← tsum_geometric_of_norm_lt_one hnorm2, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hexp : Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β)) = u * (u ^ 2) ^ k := by
    rw [Complex.exp_nat_mul]
    change u ^ (2 * k + 1) = u * (u ^ 2) ^ k
    rw [← pow_mul, pow_succ', mul_comm]
  rw [hexp, neg_eq_neg_one_mul (u ^ 2), mul_pow]
  ring

/-- Summing `1 / cosh(θ - β_j)` over `j ∈ range J` yields eq. (748) with moments (754). -/
theorem sum_inv_cosh_eq_tsum (J : ℕ) (β μ : ℕ → ℂ) (m_a m_b θ : ℂ)
    (hm_a : m_a ≠ 0) (hm_b : m_b ≠ 0)
    (hμ : ∀ j ∈ Finset.range J, μ j / (m_a * m_b) = Complex.exp (β j))
    (hre : ∀ j ∈ Finset.range J, θ.re < (β j).re) :
    ∑ j ∈ Finset.range J, 1 / Complex.cosh (θ - β j) =
      2 * ∑' k : ℕ, (-1 : ℂ) ^ k *
        (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) *
        (m_a * m_b) ^ (2 * k + 1) * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
  have hm : m_a * m_b ≠ 0 := mul_ne_zero hm_a hm_b
  have hsum_j : ∀ j ∈ Finset.range J,
      Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β j)) :=
    fun j hj ↦ (summable_inv_cosh_terms (hre j hj)).of_norm
  calc
    ∑ j ∈ Finset.range J, 1 / Complex.cosh (θ - β j)
      = ∑ j ∈ Finset.range J,
          2 * ∑' k : ℕ, (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ inv_cosh_eq_tsum (hre j hj)
    _ = 2 * ∑ j ∈ Finset.range J,
          ∑' k : ℕ, (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β j)) := by
        rw [← Finset.mul_sum]
    _ = 2 * ∑' k : ℕ, ∑ j ∈ Finset.range J,
          (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ - β j)) := by
        rw [Summable.tsum_finsetSum hsum_j]
    _ = 2 * ∑' k : ℕ, (-1 : ℂ) ^ k *
          (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) *
          (m_a * m_b) ^ (2 * k + 1) * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hβ : Complex.exp (-(((2 * k + 1 : ℕ) : ℂ) * β j)) =
            (μ j)⁻¹ ^ (2 * k + 1) * (m_a * m_b) ^ (2 * k + 1) := by
          have hexpβ : Complex.exp (β j) ≠ 0 := Complex.exp_ne_zero _
          have hμ_inv : (Complex.exp (β j))⁻¹ = (μ j)⁻¹ * (m_a * m_b) := by
            rw [← hμ j hj, inv_div, div_eq_mul_inv, mul_comm]
          rw [Complex.exp_neg, Complex.exp_nat_mul, ← inv_pow, hμ_inv, mul_pow]
        rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, hβ]
        ring

private lemma summable_odd_deriv_bound {c : ℕ → ℂ} {B R : ℝ} (hRB : R < B)
    (hc : Summable fun k : ℕ ↦ ‖c k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * B)) :
    Summable fun k : ℕ ↦
      ((2 * k + 1 : ℕ) : ℝ) * ‖c k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by
  have hδ : 0 < B - R := sub_pos.2 hRB
  refine (hc.mul_left (B - R)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hle : ((2 * k + 1 : ℕ) : ℝ) * (B - R) ≤
      Real.exp (((2 * k + 1 : ℕ) : ℝ) * (B - R)) := by
    linarith [Real.add_one_le_exp (((2 * k + 1 : ℕ) : ℝ) * (B - R))]
  have hle' : ((2 * k + 1 : ℕ) : ℝ) ≤
      (B - R)⁻¹ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * (B - R)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    exact hle
  have hexp : Real.exp (((2 * k + 1 : ℕ) : ℝ) * (B - R)) *
      Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) =
      Real.exp (((2 * k + 1 : ℕ) : ℝ) * B) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ((2 * k + 1 : ℕ) : ℝ) * ‖c k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)
      ≤ ((B - R)⁻¹ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * (B - R))) * ‖c k‖ *
          Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by gcongr
    _ = (B - R)⁻¹ * (‖c k‖ *
          (Real.exp (((2 * k + 1 : ℕ) : ℝ) * (B - R)) *
            Real.exp (((2 * k + 1 : ℕ) : ℝ) * R))) := by ring
    _ = (B - R)⁻¹ * (‖c k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * B)) := by rw [hexp]

private lemma summable_odd_exp_on_re_le {c : ℕ → ℂ} {B : ℝ}
    (hc : Summable fun k : ℕ ↦ ‖c k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * B))
    {θ : ℂ} (hθ : θ.re ≤ B) :
    Summable fun k : ℕ ↦ c k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
  refine .of_norm <| hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (((2 * k + 1 : ℕ) : ℂ) * θ).re = ((2 * k + 1 : ℕ) : ℝ) * θ.re := by simp
  rw [hre]
  gcongr

/-- Logarithmic derivative of `masslessSRLTsum ghat` for odd couplings when the exponential
series converges on `{θ | θ.re < B}`. -/
theorem masslessSRLTsum_logDeriv (ghat : ℕ → ℂ) (B : ℝ)
    (hodd : ∀ k : ℕ, ghat (2 * k) = 0)
    (hsum : Summable fun k : ℕ ↦
      ‖ghat (2 * k + 1)‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * B))
    {θ : ℂ} (hθ : θ.re < B) :
    (-Complex.I) * (deriv (masslessSRLTsum ghat) θ / masslessSRLTsum ghat θ) =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) / 2) * ghat (2 * k + 1) *
        Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
  have htsum_odd : ∀ z : ℂ,
      (∑' s : ℕ, ghat s * Complex.exp ((s : ℂ) * z)) =
        ∑' k : ℕ, ghat (2 * k + 1) * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * z) := by
    intro z
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
      intro a b h
      dsimp at h
      omega
    have hsupp : Function.support (fun s : ℕ ↦ ghat s * Complex.exp ((s : ℂ) * z)) ⊆
        Set.range (fun k : ℕ ↦ 2 * k + 1) := by
      intro s hs
      rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
      · exact False.elim (hs (by simp [hodd k]))
      · exact ⟨k, rfl⟩
    exact (hinj.tsum_eq hsupp).symm
  set R : ℝ := (θ.re + B) / 2
  have hθR : θ.re < R := by dsimp [R]; linarith
  have hRB : R < B := by dsimp [R]; linarith
  set t : Set ℂ := {z : ℂ | z.re < R}
  have ht : IsOpen t := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ t := by
    intro x hx y hy a b ha hb hab
    simpa [t, Complex.add_re, Complex.smul_re] using convex_Iio R hx hy ha hb hab
  let g : ℕ → ℂ → ℂ := fun k z ↦ ghat (2 * k + 1) * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * z)
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    (((2 * k + 1 : ℕ) : ℂ) * ghat (2 * k + 1)) * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * z)
  let u : ℕ → ℝ := fun k ↦
    ((2 * k + 1 : ℕ) : ℝ) * ‖ghat (2 * k + 1)‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)
  have hu : Summable u := summable_odd_deriv_bound hRB hsum
  have hg : ∀ k z, z ∈ t → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have hz : HasDerivAt (fun w : ℂ ↦ ((2 * k + 1 : ℕ) : ℂ) * w)
        ((2 * k + 1 : ℕ) : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((2 * k + 1 : ℕ) : ℂ)
    refine (hz.cexp.const_mul (ghat (2 * k + 1))).congr_deriv ?_
    dsimp [g']
    ring
  have hg' : ∀ k z, z ∈ t → ‖g' k z‖ ≤ u k := by
    intro k z hz
    dsimp [g', u]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
    have hre : (((2 * k + 1 : ℕ) : ℂ) * z).re = ((2 * k + 1 : ℕ) : ℝ) * z.re := by simp
    rw [hre]
    have hle : z.re ≤ R := le_of_lt hz
    gcongr
  have hg0 : Summable fun k : ℕ ↦ g k θ := summable_odd_exp_on_re_le hsum hθ.le
  have htsum_deriv : HasDerivAt (fun z ↦ ∑' k : ℕ, g k z) (∑' k : ℕ, g' k θ) θ :=
    hasDerivAt_tsum_of_isPreconnected hu ht hconv.isPreconnected hg hg' hθR hg0 hθR
  have hcexp := ((htsum_deriv.const_mul Complex.I).div_const 2).cexp
  have hcongr : HasDerivAt (masslessSRLTsum ghat)
      (masslessSRLTsum ghat θ * (Complex.I * (∑' k : ℕ, g' k θ) / 2)) θ := by
    refine hcexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
    · rw [masslessSRLTsum_apply, htsum_odd z]
    · rw [masslessSRLTsum_apply, htsum_odd θ]
  have hne : masslessSRLTsum ghat θ ≠ 0 := by
    rw [masslessSRLTsum_apply]
    exact Complex.exp_ne_zero _
  rw [hcongr.deriv, mul_div_cancel_left₀ _ hne]
  have hI : (-Complex.I) * (Complex.I * (∑' k : ℕ, g' k θ) / 2) =
      (1 / 2 : ℂ) * ∑' k : ℕ, g' k θ := by
    have hI2 : (-Complex.I) * Complex.I = 1 := by simp
    calc
      (-Complex.I) * (Complex.I * (∑' k : ℕ, g' k θ) / 2)
        = ((-Complex.I) * Complex.I / 2) * ∑' k : ℕ, g' k θ := by ring
      _ = (1 / 2 : ℂ) * ∑' k : ℕ, g' k θ := by rw [hI2]
  rw [hI, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp [g']
  ring

private lemma tsum_odd_exp_eq_imp {c₁ c₂ : ℕ → ℂ} {R : ℝ}
    (hc₁ : Summable fun k : ℕ ↦ ‖c₁ k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R))
    (hc₂ : Summable fun k : ℕ ↦ ‖c₂ k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R))
    (heq : ∀ θ : ℝ, θ < R →
      (∑' k : ℕ, c₁ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ)) =
        ∑' k : ℕ, c₂ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ)) :
    ∀ k : ℕ, c₁ k = c₂ k := by
  set d : ℕ → ℂ := fun k ↦ c₁ k - c₂ k
  have hd : Summable fun k : ℕ ↦ ‖d k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by
    refine (hc₁.add hc₂).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    calc
      ‖d k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)
        ≤ (‖c₁ k‖ + ‖c₂ k‖) * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by
          gcongr; exact norm_sub_le _ _
      _ = _ := add_mul _ _ _
  have hd_zero : ∀ θ : ℝ, θ < R →
      (∑' k : ℕ, d k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ)) = 0 := by
    intro θ hθ
    have h1 := (summable_odd_exp_on_re_le hc₁ (θ := (θ : ℂ)) (by simpa using hθ.le))
    have h2 := (summable_odd_exp_on_re_le hc₂ (θ := (θ : ℂ)) (by simpa using hθ.le))
    have hfun : (fun k : ℕ ↦ d k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ)) =
        fun k : ℕ ↦ c₁ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) -
          c₂ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
      ext k; simp [d, sub_mul]
    rw [hfun, Summable.tsum_sub h1 h2, heq θ hθ, sub_self]
  intro k
  suffices h0 : d k = 0 from sub_eq_zero.1 h0
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hnorm_le : ∀ θ : ℝ, θ ≤ R - 1 →
        ‖d k‖ ≤ Real.exp (2 * (θ - R)) *
          ((∑' j : ℕ, ‖d j‖ * Real.exp (((2 * j + 1 : ℕ) : ℝ) * R)) /
            Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by
      intro θ hθ
      have hθR : θ < R := by linarith
      have hsθ := summable_odd_exp_on_re_le hd (θ := (θ : ℂ)) (by simpa using hθR.le)
      have hsplit := hsθ.sum_add_tsum_nat_add k
      have hrange : ∑ i ∈ Finset.range k, d i * Complex.exp (((2 * i + 1 : ℕ) : ℂ) * θ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi), zero_mul]
      rw [hrange, zero_add, hd_zero θ hθR] at hsplit
      have hshift : Summable fun m : ℕ ↦
          d (m + k) * Complex.exp (((2 * (m + k) + 1 : ℕ) : ℂ) * θ) :=
        (summable_nat_add_iff k).2 hsθ
      have hhead := hshift.tsum_eq_zero_add
      rw [hsplit, zero_add] at hhead
      have htail : Summable fun m : ℕ ↦
          d (m + 1 + k) * Complex.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℂ) * θ) := by
        simpa [add_assoc] using (summable_nat_add_iff 1).2 hshift
      have htail_sub : Summable fun m : ℕ ↦
          d (m + 1 + k) * Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ) := by
        refine (htail.mul_left (Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ))⁻¹).congr fun m ↦ ?_
        rw [mul_left_comm, ← Complex.exp_neg, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hfactor : (∑' m : ℕ, d (m + 1 + k) *
          Complex.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℂ) * θ)) =
          Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) *
            ∑' m : ℕ, d (m + 1 + k) * Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ) := by
        rw [← htail_sub.tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hfactor, mul_comm (d k), ← mul_add, eq_comm, mul_eq_zero] at hhead
      rcases hhead with hexp0 | hsum0
      · exact False.elim (Complex.exp_ne_zero _ hexp0)
      · have hdk : d k = -∑' m : ℕ, d (m + 1 + k) *
            Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ) := eq_neg_of_add_eq_zero_left hsum0
        have htail_norm : Summable fun m : ℕ ↦
            ‖d (m + 1 + k) * Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ)‖ := htail_sub.norm
        have htail_hd : Summable fun m : ℕ ↦
            ‖d (m + 1 + k)‖ * Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R) := by
          simpa [add_assoc] using ((summable_nat_add_iff (1 + k)).2 hd)
        calc
          ‖d k‖ = ‖∑' m : ℕ, d (m + 1 + k) * Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ)‖ := by
            rw [hdk, norm_neg]
          _ ≤ ∑' m : ℕ, ‖d (m + 1 + k) * Complex.exp (((2 * (m + 1) : ℕ) : ℂ) * θ)‖ :=
            norm_tsum_le_tsum_norm htail_norm
          _ ≤ ∑' m : ℕ, Real.exp (2 * (θ - R)) *
                ((‖d (m + 1 + k)‖ * Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R)) /
                  Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) htail_norm
              (((htail_hd.div_const _).mul_left _))
            rw [norm_mul, Complex.norm_exp]
            have hre : (((2 * (m + 1) : ℕ) : ℂ) * (θ : ℂ)).re =
                ((2 * (m + 1) : ℕ) : ℝ) * θ := by simp
            rw [hre]
            have hexp_split : Real.exp (((2 * (m + 1) : ℕ) : ℝ) * θ) =
                Real.exp (((2 * (m + 1) : ℕ) : ℝ) * (θ - R)) *
                  (Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R) /
                    Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by
              rw [← Real.exp_sub, ← Real.exp_add]
              congr 1
              push_cast
              ring
            rw [hexp_split]
            have hm_le : ((2 * (m + 1) : ℕ) : ℝ) * (θ - R) ≤ 2 * (θ - R) := by
              have h2m : (2 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by
                norm_cast
                omega
              nlinarith [hθR]
            have hexp_le : Real.exp (((2 * (m + 1) : ℕ) : ℝ) * (θ - R)) ≤
                Real.exp (2 * (θ - R)) := Real.exp_le_exp.2 hm_le
            calc
              ‖d (m + 1 + k)‖ *
                  (Real.exp (((2 * (m + 1) : ℕ) : ℝ) * (θ - R)) *
                    (Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R) /
                      Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)))
                ≤ ‖d (m + 1 + k)‖ *
                    (Real.exp (2 * (θ - R)) *
                      (Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R) /
                        Real.exp (((2 * k + 1 : ℕ) : ℝ) * R))) := by gcongr
              _ = Real.exp (2 * (θ - R)) *
                    ((‖d (m + 1 + k)‖ * Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R)) /
                      Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by ring
          _ = Real.exp (2 * (θ - R)) *
                ((∑' m : ℕ, ‖d (m + 1 + k)‖ * Real.exp (((2 * (m + 1 + k) + 1 : ℕ) : ℝ) * R)) /
                  Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by
            rw [tsum_mul_left, tsum_div_const]
          _ ≤ Real.exp (2 * (θ - R)) *
                ((∑' j : ℕ, ‖d j‖ * Real.exp (((2 * j + 1 : ℕ) : ℝ) * R)) /
                  Real.exp (((2 * k + 1 : ℕ) : ℝ) * R)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
            have hshift_nonneg : ∀ j,
                0 ≤ ‖d j‖ * Real.exp (((2 * j + 1 : ℕ) : ℝ) * R) := fun _ ↦ by positivity
            have htail_le : (∑' m : ℕ, ‖d (m + (1 + k))‖ *
                Real.exp (((2 * (m + (1 + k)) + 1 : ℕ) : ℝ) * R)) ≤
                ∑' j : ℕ, ‖d j‖ * Real.exp (((2 * j + 1 : ℕ) : ℝ) * R) := by
              have hs_sum := hd.sum_add_tsum_nat_add (1 + k)
              have hfin_nonneg : 0 ≤ ∑ i ∈ Finset.range (1 + k),
                  ‖d i‖ * Real.exp (((2 * i + 1 : ℕ) : ℝ) * R) :=
                Finset.sum_nonneg fun i _ ↦ hshift_nonneg i
              linarith
            simpa [add_assoc] using htail_le
    have htend : Tendsto (fun θ : ℝ ↦ Real.exp (2 * (θ - R)) *
        ((∑' j : ℕ, ‖d j‖ * Real.exp (((2 * j + 1 : ℕ) : ℝ) * R)) /
          Real.exp (((2 * k + 1 : ℕ) : ℝ) * R))) atBot (𝓝 0) := by
      have hsub : Tendsto (fun θ : ℝ ↦ θ - R) atBot atBot := by
        simpa [sub_eq_add_neg] using
          ((tendsto_id : Tendsto id atBot atBot).atBot_add (tendsto_const_nhds (x := -R)))
      have h1 : Tendsto (fun θ : ℝ ↦ 2 * (θ - R)) atBot atBot := hsub.const_mul_atBot zero_lt_two
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const _
    have hnorm0 : ‖d k‖ ≤ 0 :=
      ge_of_tendsto htend (eventually_atBot.2 ⟨R - 1, fun θ hθ ↦ hnorm_le θ hθ⟩)
    exact norm_le_zero_iff.1 hnorm0

private lemma cosh_ne_zero_of_re_lt {θ β : ℂ} (h : θ.re < β.re) :
    Complex.cosh (θ - β) ≠ 0 := by
  intro h0
  have hsum0 : Complex.exp (θ - β) + Complex.exp (-(θ - β)) = 0 := by
    rw [Complex.cosh] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right two_ne_zero
  have hsq : Complex.exp (θ - β) ^ 2 = -1 := by
    have hmul := congr_arg (· * Complex.exp (θ - β)) hsum0
    simp only [add_mul, zero_mul, Complex.exp_neg,
      inv_mul_cancel₀ (Complex.exp_ne_zero _)] at hmul
    rw [← sq] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hnorm : ‖Complex.exp (θ - β)‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_neg, norm_one]
  rw [Complex.norm_exp, Complex.sub_re] at hnorm
  have hexp_lt : Real.exp (θ.re - β.re) < 1 := Real.exp_lt_one_iff.2 (sub_lt_zero.2 h)
  have hexp_pos : 0 < Real.exp (θ.re - β.re) := Real.exp_pos _
  rcases sq_eq_one_iff.1 hnorm with h1 | hm1 <;> linarith

/-- Coefficient matching (eq. (759)): equating `masslessSRLTsum ghat θ` with `∏ j < J, cddT (β j) θ`
on `{θ | θ.re < B}` forces `b_{2k+1} (m_a m_b)^{2k+1} = ((2k+1)/4) (-1)^k \hat g_{2k+1}`
for every `k : ℕ`. -/
theorem cdd_coeff_matching (J : ℕ) (β μ : ℕ → ℂ) (m_a m_b : ℂ) (ghat : ℕ → ℂ) (B : ℝ)
    (hm_a : m_a ≠ 0) (hm_b : m_b ≠ 0)
    (hμ : ∀ j ∈ Finset.range J, μ j / (m_a * m_b) = Complex.exp (β j))
    (hB : ∀ j ∈ Finset.range J, B ≤ (β j).re)
    (hodd : ∀ k : ℕ, ghat (2 * k) = 0)
    (hsum : Summable fun k : ℕ ↦
      ‖ghat (2 * k + 1)‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * B))
    (hmatch : ∀ θ : ℂ, θ.re < B →
      masslessSRLTsum ghat θ = ∏ j ∈ Finset.range J, cddT (β j) θ) :
    ∀ k : ℕ,
      (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) * (m_a * m_b) ^ (2 * k + 1) =
        (((2 * k + 1 : ℕ) : ℂ) / 4) * (-1 : ℂ) ^ k * ghat (2 * k + 1) := by
  set R : ℝ := B - 1
  have hRB : R < B := by dsimp [R]; linarith
  let c₁ : ℕ → ℂ := fun k ↦ (((2 * k + 1 : ℕ) : ℂ) / 2) * ghat (2 * k + 1)
  let c₂ : ℕ → ℂ := fun k ↦
    2 * (-1 : ℂ) ^ k * (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) * (m_a * m_b) ^ (2 * k + 1)
  have hc₁ : Summable fun k : ℕ ↦ ‖c₁ k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by
    have hs := (summable_odd_deriv_bound hRB hsum).mul_left (1 / 2 : ℝ)
    refine hs.congr fun k ↦ ?_
    dsimp [c₁]
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    ring
  have hc₂ : Summable fun k : ℕ ↦ ‖c₂ k‖ * Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) := by
    have hj_sum : ∀ j ∈ Finset.range J, Summable fun k : ℕ ↦
        ‖(-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * ((R : ℂ) - β j))‖ :=
      fun j hj ↦ summable_inv_cosh_terms (by simpa using lt_of_lt_of_le hRB (hB j hj))
    have hmaj : Summable fun k : ℕ ↦ 2 * ∑ j ∈ Finset.range J,
        ‖(-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * ((R : ℂ) - β j))‖ :=
      (summable_sum hj_sum).mul_left 2
    refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hexp_norm : Real.exp (((2 * k + 1 : ℕ) : ℝ) * R) =
        ‖Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (R : ℂ))‖ := by
      rw [Complex.norm_exp]
      congr 1
      simp
    rw [hexp_norm, ← norm_mul]
    have hrewrite : c₂ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (R : ℂ)) =
        2 * ∑ j ∈ Finset.range J,
          (-1 : ℂ) ^ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * ((R : ℂ) - β j)) := by
      dsimp [c₂]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hβ : Complex.exp (-(((2 * k + 1 : ℕ) : ℂ) * β j)) =
          (μ j)⁻¹ ^ (2 * k + 1) * (m_a * m_b) ^ (2 * k + 1) := by
        have hμ_inv : (Complex.exp (β j))⁻¹ = (μ j)⁻¹ * (m_a * m_b) := by
          rw [← hμ j hj, inv_div, div_eq_mul_inv, mul_comm]
        rw [Complex.exp_neg, Complex.exp_nat_mul, ← inv_pow, hμ_inv, mul_pow]
      rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, hβ]
      ring
    rw [hrewrite, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
  have heq : ∀ θ : ℝ, θ < R →
      (∑' k : ℕ, c₁ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ)) =
        ∑' k : ℕ, c₂ k * Complex.exp (((2 * k + 1 : ℕ) : ℂ) * θ) := by
    intro θ hθR
    have hθB : (θ : ℂ).re < B := by simpa using hθR.trans hRB
    have hopen : IsOpen {z : ℂ | z.re < B} := isOpen_lt Complex.continuous_re continuous_const
    have hev : masslessSRLTsum ghat =ᶠ[𝓝 (θ : ℂ)]
        fun z ↦ ∏ j ∈ Finset.range J, cddT (β j) z :=
      Filter.eventually_of_mem (hopen.mem_nhds hθB) fun z hz ↦ hmatch z hz
    have hderiv : deriv (masslessSRLTsum ghat) (θ : ℂ) =
        deriv (fun z ↦ ∏ j ∈ Finset.range J, cddT (β j) z) (θ : ℂ) := hev.deriv_eq
    have hval : masslessSRLTsum ghat (θ : ℂ) = ∏ j ∈ Finset.range J, cddT (β j) (θ : ℂ) :=
      hmatch (θ : ℂ) hθB
    have hre : ∀ j ∈ Finset.range J, (θ : ℂ).re < (β j).re := fun j hj ↦
      lt_of_lt_of_le hθB (hB j hj)
    have hcosh : ∀ j ∈ Finset.range J, Complex.cosh ((θ : ℂ) - β j) ≠ 0 :=
      fun j hj ↦ cosh_ne_zero_of_re_lt (hre j hj)
    have hlhs := masslessSRLTsum_logDeriv ghat B hodd hsum hθB
    have hrhs := prod_cddT_logDeriv (Finset.range J) β (θ : ℂ) hcosh
    have htsum := sum_inv_cosh_eq_tsum J β μ m_a m_b (θ : ℂ) hm_a hm_b hμ hre
    rw [hderiv, hval, hrhs, htsum, ← tsum_mul_left] at hlhs
    rw [← hlhs]
    refine tsum_congr fun k ↦ ?_
    dsimp [c₂]
    ring
  intro k
  have hk := tsum_odd_exp_eq_imp hc₁ hc₂ heq k
  dsimp [c₁, c₂] at hk
  have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) * (m_a * m_b) ^ (2 * k + 1)
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          ((∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) * (m_a * m_b) ^ (2 * k + 1)) := by
        rw [hm1, one_mul]
    _ = ((-1 : ℂ) ^ k / 2) *
          (2 * (-1 : ℂ) ^ k *
            (∑ j ∈ Finset.range J, (μ j)⁻¹ ^ (2 * k + 1)) * (m_a * m_b) ^ (2 * k + 1)) := by
        ring
    _ = ((-1 : ℂ) ^ k / 2) * ((((2 * k + 1 : ℕ) : ℂ) / 2) * ghat (2 * k + 1)) := by rw [← hk]
    _ = (((2 * k + 1 : ℕ) : ℂ) / 4) * (-1 : ℂ) ^ k * ghat (2 * k + 1) := by ring

/-! ### Fundamental Block `cddF` and Conjugate-Pair Factorization -/

/-- Fundamental CDD block `F_γ(θ) = (sinh θ - i sin(πγ)) / (sinh θ + i sin(πγ))` (eq. (806)). -/
def cddF (γ θ : ℂ) : ℂ :=
  (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ)) /
    (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ))

theorem cddF_def :
    cddF = fun γ θ ↦
      (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ)) /
        (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ)) := (rfl)

@[simp]
theorem cddF_apply (γ θ : ℂ) :
    cddF γ θ = (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ)) /
      (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ)) := (rfl)

private lemma cddT_conj_pair_den_mul (α θ : ℂ) :
    (Complex.I * Complex.exp (Complex.I * Real.pi * α) + Complex.exp θ) *
      (Complex.I * Complex.exp (-Complex.I * Real.pi * α) + Complex.exp θ) =
      2 * Complex.exp θ * (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * (α + 1 / 2))) := by
  have hcos : Complex.exp (Complex.I * Real.pi * α) + Complex.exp (-Complex.I * Real.pi * α) =
      2 * Complex.cos (Real.pi * α) := by
    rw [Complex.cos]
    have h1 : Complex.I * Real.pi * α = Real.pi * α * Complex.I := by ring
    have h2 : -Complex.I * Real.pi * α = -(Real.pi * α) * Complex.I := by ring
    rw [h1, h2]
    ring
  have hsin : Complex.sin (Real.pi * (α + 1 / 2)) = Complex.cos (Real.pi * α) := by
    rw [mul_add, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, Complex.sin_add_pi_div_two]
  have hexp :
      Complex.exp (Complex.I * Real.pi * α) * Complex.exp (-Complex.I * Real.pi * α) = 1 := by
    rw [← Complex.exp_add, show Complex.I * Real.pi * α + -Complex.I * Real.pi * α = 0 by ring,
      Complex.exp_zero]
  have hsinh : Complex.exp θ - Complex.exp (-θ) = 2 * Complex.sinh θ := by
    rw [Complex.sinh]; ring
  calc
    (Complex.I * Complex.exp (Complex.I * Real.pi * α) + Complex.exp θ) *
        (Complex.I * Complex.exp (-Complex.I * Real.pi * α) + Complex.exp θ)
      = Complex.I ^ 2 *
          (Complex.exp (Complex.I * Real.pi * α) * Complex.exp (-Complex.I * Real.pi * α)) +
          Complex.I * Complex.exp θ *
            (Complex.exp (Complex.I * Real.pi * α) + Complex.exp (-Complex.I * Real.pi * α)) +
          Complex.exp θ * Complex.exp θ := by ring
    _ = -1 + Complex.I * Complex.exp θ * (2 * Complex.cos (Real.pi * α)) +
          Complex.exp θ * Complex.exp θ := by rw [hexp, Complex.I_sq, hcos]; ring
    _ = Complex.exp θ * ((Complex.exp θ - Complex.exp (-θ)) +
          2 * Complex.I * Complex.cos (Real.pi * α)) := by
        rw [mul_add, mul_sub, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero θ)]
        ring
    _ = 2 * Complex.exp θ * (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * (α + 1 / 2))) := by
        rw [hsinh, hsin]
        ring

private lemma cddT_conj_pair_num_mul (α θ : ℂ) :
    (Complex.I * Complex.exp (Complex.I * Real.pi * α) - Complex.exp θ) *
      (Complex.I * Complex.exp (-Complex.I * Real.pi * α) - Complex.exp θ) =
      2 * Complex.exp θ * (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * (α + 1 / 2))) := by
  have hcos : Complex.exp (Complex.I * Real.pi * α) + Complex.exp (-Complex.I * Real.pi * α) =
      2 * Complex.cos (Real.pi * α) := by
    rw [Complex.cos]
    have h1 : Complex.I * Real.pi * α = Real.pi * α * Complex.I := by ring
    have h2 : -Complex.I * Real.pi * α = -(Real.pi * α) * Complex.I := by ring
    rw [h1, h2]
    ring
  have hsin : Complex.sin (Real.pi * (α + 1 / 2)) = Complex.cos (Real.pi * α) := by
    rw [mul_add, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, Complex.sin_add_pi_div_two]
  have hexp :
      Complex.exp (Complex.I * Real.pi * α) * Complex.exp (-Complex.I * Real.pi * α) = 1 := by
    rw [← Complex.exp_add, show Complex.I * Real.pi * α + -Complex.I * Real.pi * α = 0 by ring,
      Complex.exp_zero]
  have hsinh : Complex.exp θ - Complex.exp (-θ) = 2 * Complex.sinh θ := by
    rw [Complex.sinh]; ring
  calc
    (Complex.I * Complex.exp (Complex.I * Real.pi * α) - Complex.exp θ) *
        (Complex.I * Complex.exp (-Complex.I * Real.pi * α) - Complex.exp θ)
      = Complex.I ^ 2 *
          (Complex.exp (Complex.I * Real.pi * α) * Complex.exp (-Complex.I * Real.pi * α)) -
          Complex.I * Complex.exp θ *
            (Complex.exp (Complex.I * Real.pi * α) + Complex.exp (-Complex.I * Real.pi * α)) +
          Complex.exp θ * Complex.exp θ := by ring
    _ = -1 - Complex.I * Complex.exp θ * (2 * Complex.cos (Real.pi * α)) +
          Complex.exp θ * Complex.exp θ := by rw [hexp, Complex.I_sq, hcos]; ring
    _ = Complex.exp θ * ((Complex.exp θ - Complex.exp (-θ)) -
          2 * Complex.I * Complex.cos (Real.pi * α)) := by
        rw [mul_sub, mul_sub, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero θ)]
        ring
    _ = 2 * Complex.exp θ * (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * (α + 1 / 2))) := by
        rw [hsinh, hsin]
        ring

/-- Conjugate-pair factorization (eq. (804)):
`T_{iπα}(θ) T_{-iπα}(θ) = F_{α + 1/2}(θ)`. -/
theorem cddT_conj_pair_eq_cddF (α θ : ℂ)
    (hden : Complex.sinh θ + Complex.I * Complex.sin (Real.pi * (α + 1 / 2)) ≠ 0) :
    cddT (Complex.I * Real.pi * α) θ * cddT (-Complex.I * Real.pi * α) θ = cddF (α + 1 / 2) θ := by
  have hc : 2 * Complex.exp θ ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero θ)
  have hprod : (Complex.I * Complex.exp (Complex.I * Real.pi * α) + Complex.exp θ) *
      (Complex.I * Complex.exp (-Complex.I * Real.pi * α) + Complex.exp θ) ≠ 0 := by
    rw [cddT_conj_pair_den_mul]
    exact mul_ne_zero hc hden
  have h1 : Complex.I * Complex.exp (Complex.I * Real.pi * α) + Complex.exp θ ≠ 0 :=
    fun h0 ↦ hprod (mul_eq_zero_of_left h0 _)
  have h2 : Complex.I * Complex.exp (-Complex.I * Real.pi * α) + Complex.exp θ ≠ 0 :=
    fun h0 ↦ hprod (mul_eq_zero_of_right _ h0)
  rw [cddT_eq_rational _ θ ((cosh_cddT_arg_ne_zero_iff _ θ).2 h1) h1,
    cddT_eq_rational _ θ ((cosh_cddT_arg_ne_zero_iff _ θ).2 h2) h2,
    div_mul_div_comm, cddT_conj_pair_num_mul, cddT_conj_pair_den_mul, cddF_apply,
    mul_div_mul_left _ _ hc]

/-- Derivative of `cddF γ` away from its poles. -/
theorem hasDerivAt_cddF (γ θ : ℂ)
    (hden : Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ) ≠ 0) :
    HasDerivAt (cddF γ)
      (2 * Complex.I * Complex.cosh θ * Complex.sin (Real.pi * γ) /
        (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ)) ^ 2) θ := by
  have hnum : HasDerivAt (fun z ↦ Complex.sinh z - Complex.I * Complex.sin (Real.pi * γ))
      (Complex.cosh θ) θ := (Complex.hasDerivAt_sinh θ).sub_const _
  have hden' : HasDerivAt (fun z ↦ Complex.sinh z + Complex.I * Complex.sin (Real.pi * γ))
      (Complex.cosh θ) θ := (Complex.hasDerivAt_sinh θ).add_const _
  refine (hnum.div hden' hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ring

private lemma cosh_two_mul_sub_cos_two_mul_complex (γ θ : ℂ) :
    Complex.cosh (2 * θ) - Complex.cos (2 * Real.pi * γ) =
      2 * (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ)) *
        (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ)) := by
  rw [Complex.cosh_two_mul, Complex.cosh_sq, mul_assoc (2 : ℂ) (Real.pi : ℂ) γ,
    Complex.cos_two_mul_eq_one_sub]
  calc
    Complex.sinh θ ^ 2 + 1 + Complex.sinh θ ^ 2 - (1 - 2 * Complex.sin (Real.pi * γ) ^ 2)
      = 2 * (Complex.sinh θ ^ 2 - Complex.I ^ 2 * Complex.sin (Real.pi * γ) ^ 2) := by
        rw [Complex.I_sq]; ring
    _ = _ := by ring

/-- Logarithmic derivative of `cddF γ` (eq. (817)):
`-i ∂_θ log F_γ(θ) = 4 cosh θ sin(πγ) / (cosh(2θ) - cos(2πγ))`. -/
theorem cddF_logDeriv (γ θ : ℂ)
    (hden : Complex.cosh (2 * θ) - Complex.cos (2 * Real.pi * γ) ≠ 0) :
    (-Complex.I) * (deriv (cddF γ) θ / cddF γ θ) =
      (4 * Complex.cosh θ * Complex.sin (Real.pi * γ)) /
        (Complex.cosh (2 * θ) - Complex.cos (2 * Real.pi * γ)) := by
  have hprod : 2 * (Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ)) *
      (Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ)) ≠ 0 := by
    rwa [← cosh_two_mul_sub_cos_two_mul_complex]
  have h1 : Complex.sinh θ - Complex.I * Complex.sin (Real.pi * γ) ≠ 0 :=
    fun h0 ↦ hprod (by simp [h0])
  have h2 : Complex.sinh θ + Complex.I * Complex.sin (Real.pi * γ) ≠ 0 :=
    fun h0 ↦ hprod (by simp [h0])
  rw [(hasDerivAt_cddF γ θ h2).deriv, cddF_apply, cosh_two_mul_sub_cos_two_mul_complex]
  field_simp [h1, h2]
  rw [Complex.I_sq]
  ring

/-! ### Section 3: Real TBA Kernels and Their Integrals (eqs. (823), (828)) -/

/-- Real TBA kernel `1 / cosh(θ - β)` associated to `T_β` (eqs. (797), (823)). -/
def kernelT (β θ : ℝ) : ℝ :=
  1 / Real.cosh (θ - β)

theorem kernelT_def : kernelT = fun β θ ↦ 1 / Real.cosh (θ - β) := (rfl)

@[simp]
theorem kernelT_apply (β θ : ℝ) : kernelT β θ = 1 / Real.cosh (θ - β) := (rfl)

theorem kernelT_pos (β θ : ℝ) : 0 < kernelT β θ := by
  rw [kernelT_apply]
  exact one_div_pos.2 (Real.cosh_pos (θ - β))

theorem kernelT_eq_ofReal_cddT_logDeriv (β θ : ℝ) :
    (kernelT β θ : ℂ) = (-Complex.I) * (deriv (cddT β) θ / cddT β θ) := by
  have hcosh : Complex.cosh ((θ : ℂ) - β) ≠ 0 := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
    exact (Real.cosh_pos (θ - β)).ne'
  rw [cddT_logDeriv (β : ℂ) (θ : ℂ) hcosh, kernelT_apply]
  push_cast
  rfl

/-- Real TBA kernel `4 cosh θ sin(πγ) / (cosh(2θ) - cos(2πγ))` associated to `F_γ`
(eqs. (817), (828)). -/
def kernelF (γ θ : ℝ) : ℝ :=
  (4 * Real.cosh θ * Real.sin (Real.pi * γ)) / (Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ))

theorem kernelF_def :
    kernelF = fun γ θ ↦
      (4 * Real.cosh θ * Real.sin (Real.pi * γ)) /
        (Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ)) := (rfl)

@[simp]
theorem kernelF_apply (γ θ : ℝ) :
    kernelF γ θ =
      (4 * Real.cosh θ * Real.sin (Real.pi * γ)) /
        (Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ)) := (rfl)

theorem cosh_two_mul_sub_cos_two_mul (γ θ : ℝ) :
    Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ) =
      2 * (Real.sinh θ ^ 2 + Real.sin (Real.pi * γ) ^ 2) := by
  rw [Real.cosh_two_mul, Real.cosh_sq, mul_assoc 2 Real.pi γ, Real.cos_two_mul_eq_one_sub]
  ring

theorem kernelF_den_pos {γ : ℝ} (hsin : Real.sin (Real.pi * γ) ≠ 0) (θ : ℝ) :
    0 < Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ) := by
  rw [cosh_two_mul_sub_cos_two_mul]
  positivity

theorem kernelF_eq_ofReal_cddF_logDeriv (γ θ : ℝ) (hsin : Real.sin (Real.pi * γ) ≠ 0) :
    (kernelF γ θ : ℂ) = (-Complex.I) * (deriv (cddF γ) θ / cddF γ θ) := by
  have hden : Complex.cosh (2 * (θ : ℂ)) - Complex.cos (2 * Real.pi * γ) ≠ 0 := by
    have hcast : Complex.cosh (2 * (θ : ℂ)) - Complex.cos (2 * Real.pi * γ) =
        ((Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact (kernelF_den_pos hsin θ).ne'
  rw [cddF_logDeriv (γ : ℂ) (θ : ℂ) hden, kernelF_apply]
  push_cast
  rfl

private lemma hasDerivAt_antiderivT (β θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan (Real.exp (x - β))) (kernelT β θ) θ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x - β)) (Real.exp (θ - β)) θ := by
    simpa using ((hasDerivAt_id θ).sub_const β).exp
  have harctan : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan (Real.exp (x - β)))
      (2 * (1 / (1 + Real.exp (θ - β) ^ 2) * Real.exp (θ - β))) θ :=
    hexp.arctan.const_mul 2
  refine harctan.congr_deriv ?_
  rw [kernelT_apply, Real.cosh_eq]
  field_simp [Real.exp_ne_zero (θ - β)]
  rw [Real.exp_neg, mul_add, mul_inv_cancel₀ (Real.exp_ne_zero (θ - β))]
  ring

private lemma tendsto_antiderivT_atBot (β : ℝ) :
    Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (Real.exp (θ - β))) atBot (𝓝 0) := by
  have hsub : Tendsto (fun θ : ℝ ↦ θ - β) atBot atBot := by
    simpa [sub_eq_add_neg] using
      ((tendsto_id : Tendsto id atBot atBot).atBot_add (tendsto_const_nhds (x := -β)))
  have h1 : Tendsto (fun θ : ℝ ↦ Real.exp (θ - β)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hsub
  have h2 : Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (Real.exp (θ - β))) atBot
      (𝓝 (2 * Real.arctan 0)) :=
    (Real.continuous_arctan.continuousAt.tendsto.comp h1).const_mul 2
  simpa using h2

private lemma tendsto_antiderivT_atTop (β : ℝ) :
    Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (Real.exp (θ - β))) atTop (𝓝 Real.pi) := by
  have hsub : Tendsto (fun θ : ℝ ↦ θ - β) atTop atTop := by
    simpa [sub_eq_add_neg] using
      ((tendsto_id : Tendsto id atTop atTop).atTop_add (tendsto_const_nhds (x := -β)))
  have h1 : Tendsto (fun θ : ℝ ↦ Real.exp (θ - β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hsub
  have h2 : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.exp (θ - β))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h2.const_mul 2

private lemma integrable_of_hasDerivAt_of_nonneg {F f : ℝ → ℝ} {m n : ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hderiv : ∀ x, HasDerivAt F (f x) x)
    (hbot : Tendsto F atBot (𝓝 m)) (htop : Tendsto F atTop (𝓝 n)) :
    MeasureTheory.Integrable f := by
  refine MeasureTheory.integrable_of_intervalIntegral_norm_tendsto (n - m)
    (fun R ↦ hf_cont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
  have heq : ∀ R : ℝ, ∫ x in (-R)..R, ‖f x‖ = F R - F (-R) := by
    intro R
    simp_rw [Real.norm_of_nonneg (hf_nonneg _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv x) (hf_cont.intervalIntegrable (-R) R)
  simp_rw [id_eq, heq]
  exact htop.sub (hbot.comp tendsto_neg_atTop_atBot)

/-- Integrability of `kernelT β` over `ℝ`. -/
theorem integrable_kernelT (β : ℝ) : MeasureTheory.Integrable (kernelT β) := by
  have hcont : Continuous (kernelT β) := by
    refine continuous_const.div (Real.continuous_cosh.comp (continuous_id.sub continuous_const))
      fun θ ↦ (Real.cosh_pos (θ - β)).ne'
  exact integrable_of_hasDerivAt_of_nonneg hcont (fun θ ↦ (kernelT_pos β θ).le)
    (hasDerivAt_antiderivT β) (tendsto_antiderivT_atBot β) (tendsto_antiderivT_atTop β)

/-- Integral of `kernelT β / (2π)` over `ℝ` (eq. (823)): `∫ θ, kernelT β θ / (2π) = 1 / 2`. -/
theorem integral_kernelT (β : ℝ) : ∫ θ : ℝ, kernelT β θ / (2 * Real.pi) = 1 / 2 := by
  have hint : ∫ θ : ℝ, kernelT β θ = Real.pi := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto (hasDerivAt_antiderivT β)
      (integrable_kernelT β) (tendsto_antiderivT_atBot β) (tendsto_antiderivT_atTop β)
    simpa using h
  rw [MeasureTheory.integral_div, hint]
  field_simp [Real.pi_ne_zero]

private lemma hasDerivAt_antiderivF {γ : ℝ} (hsin : Real.sin (Real.pi * γ) ≠ 0) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan (Real.sinh x / Real.sin (Real.pi * γ)))
      (kernelF γ θ) θ := by
  have hq : HasDerivAt (fun x : ℝ ↦ Real.sinh x / Real.sin (Real.pi * γ))
      (Real.cosh θ / Real.sin (Real.pi * γ)) θ :=
    (Real.hasDerivAt_sinh θ).div_const _
  have harctan := hq.arctan.const_mul 2
  refine harctan.congr_deriv ?_
  rw [kernelF_apply, cosh_two_mul_sub_cos_two_mul]
  field_simp [hsin]
  ring

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have hfun : Real.sinh = fun x : ℝ ↦ (Real.exp x + -Real.exp (-x)) / 2 := by
    ext x
    rw [Real.sinh_eq, sub_eq_add_neg]
  rw [hfun]
  have hneg : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  exact (Real.tendsto_exp_atTop.atTop_add hneg).atTop_div_const zero_lt_two

private lemma tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot := by
  have hfun : Real.sinh = fun x : ℝ ↦ -Real.sinh (-x) := by
    ext x
    rw [Real.sinh_neg, neg_neg]
  rw [hfun]
  exact tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop.comp tendsto_neg_atBot_atTop)

private lemma tendsto_antiderivF_atTop {γ : ℝ} (hsin : Real.sin (Real.pi * γ) ≠ 0) :
    Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atTop
      (𝓝 (if 0 < Real.sin (Real.pi * γ) then Real.pi else -Real.pi)) := by
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
    have hq : Tendsto (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) atTop atBot := by
      have hfun : (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) =
          fun θ : ℝ ↦ -(Real.sinh θ / (-Real.sin (Real.pi * γ))) := by
        ext θ
        rw [div_neg, neg_neg]
      rw [hfun]
      exact tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop.atTop_div_const (neg_pos.2 hneg))
    have ha : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atTop
        (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hq
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), mul_neg] using ha.const_mul 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hq : Tendsto (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) atTop atTop :=
      tendsto_sinh_atTop.atTop_div_const hpos
    have ha : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atTop
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hq
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using ha.const_mul 2

private lemma tendsto_antiderivF_atBot {γ : ℝ} (hsin : Real.sin (Real.pi * γ) ≠ 0) :
    Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atBot
      (𝓝 (if 0 < Real.sin (Real.pi * γ) then -Real.pi else Real.pi)) := by
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
    have hq : Tendsto (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) atBot atTop := by
      have hfun : (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) =
          fun θ : ℝ ↦ -(Real.sinh θ / (-Real.sin (Real.pi * γ))) := by
        ext θ
        rw [div_neg, neg_neg]
      rw [hfun]
      exact tendsto_neg_atBot_atTop.comp (tendsto_sinh_atBot.atBot_div_const (neg_pos.2 hneg))
    have ha : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atBot
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hq
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using ha.const_mul 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hq : Tendsto (fun θ : ℝ ↦ Real.sinh θ / Real.sin (Real.pi * γ)) atBot atBot :=
      tendsto_sinh_atBot.atBot_div_const hpos
    have ha : Tendsto (fun θ : ℝ ↦ Real.arctan (Real.sinh θ / Real.sin (Real.pi * γ))) atBot
        (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hq
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), mul_neg] using ha.const_mul 2

/-- Integrability of `kernelF γ` over `ℝ` whenever `sin(πγ) ≠ 0`. -/
theorem integrable_kernelF (γ : ℝ) (hsin : Real.sin (Real.pi * γ) ≠ 0) :
    MeasureTheory.Integrable (kernelF γ) := by
  have hcont : Continuous (kernelF γ) := by
    have hfun : kernelF γ = fun θ : ℝ ↦
        (4 * Real.cosh θ * Real.sin (Real.pi * γ)) /
          (Real.cosh (2 * θ) - Real.cos (2 * Real.pi * γ)) := funext (kernelF_apply γ)
    rw [hfun]
    refine Continuous.div
      ((continuous_const.mul Real.continuous_cosh).mul continuous_const)
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const)
      fun θ ↦ (kernelF_den_pos hsin θ).ne'
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · have hnonneg : ∀ θ : ℝ, 0 ≤ (-kernelF γ) θ := by
      intro θ
      change 0 ≤ -kernelF γ θ
      rw [kernelF_apply]
      refine neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg ?_ (kernelF_den_pos hsin θ).le)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.cosh_pos θ).le) hneg.le
    have hint_neg : MeasureTheory.Integrable (-kernelF γ) :=
      integrable_of_hasDerivAt_of_nonneg hcont.neg hnonneg
        (fun x ↦ (hasDerivAt_antiderivF hsin x).neg)
        (tendsto_antiderivF_atBot hsin).neg (tendsto_antiderivF_atTop hsin).neg
    exact MeasureTheory.integrable_neg_iff.1 hint_neg
  · have hnonneg : ∀ θ : ℝ, 0 ≤ kernelF γ θ := by
      intro θ
      rw [kernelF_apply]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos θ).le) hpos.le)
        (kernelF_den_pos hsin θ).le
    exact integrable_of_hasDerivAt_of_nonneg hcont hnonneg (hasDerivAt_antiderivF hsin)
      (tendsto_antiderivF_atBot hsin) (tendsto_antiderivF_atTop hsin)

/-- Integral of `kernelF γ / (2π)` over `ℝ` (eq. (828)): `+1` when `sin(πγ) > 0`, `-1` when
`sin(πγ) < 0`. -/
theorem integral_kernelF (γ : ℝ) (hsin : Real.sin (Real.pi * γ) ≠ 0) :
    ∫ θ : ℝ, kernelF γ θ / (2 * Real.pi) = if 0 < Real.sin (Real.pi * γ) then 1 else -1 := by
  have hint : ∫ θ : ℝ, kernelF γ θ =
      (if 0 < Real.sin (Real.pi * γ) then Real.pi else -Real.pi) -
        (if 0 < Real.sin (Real.pi * γ) then -Real.pi else Real.pi) :=
    MeasureTheory.integral_of_hasDerivAt_of_tendsto (hasDerivAt_antiderivF hsin)
      (integrable_kernelF γ hsin) (tendsto_antiderivF_atBot hsin) (tendsto_antiderivF_atTop hsin)
  rw [MeasureTheory.integral_div, hint]
  split_ifs <;> field_simp [Real.pi_ne_zero] <;> ring

/-- Specialization of `integral_kernelF` to `γ ∈ (0, 1)`, where `sin(πγ) > 0` gives `1`. -/
theorem integral_kernelF_pos_Ioo {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ < 1) :
    ∫ θ : ℝ, kernelF γ θ / (2 * Real.pi) = 1 := by
  have hpos : 0 < Real.sin (Real.pi * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h₀) (mul_lt_of_lt_one_right Real.pi_pos h₁)
  rw [integral_kernelF γ hpos.ne', ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Specialization of `integral_kernelF` to `γ ∈ (-1, 0)`, where `sin(πγ) < 0` gives `-1`. -/
theorem integral_kernelF_neg_Ioo {γ : ℝ} (h₀ : -1 < γ) (h₁ : γ < 0) :
    ∫ θ : ℝ, kernelF γ θ / (2 * Real.pi) = -1 := by
  have hpos : 0 < Real.sin (Real.pi * (-γ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (neg_pos.2 h₁))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  have hneg : Real.sin (Real.pi * γ) < 0 := by
    rw [mul_neg, Real.sin_neg] at hpos
    linarith
  rw [integral_kernelF γ hneg.ne, ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]

/-- Counterexample showing that literal eq. (828) (`γ > 0 → 1`) requires `γ ∈ (0, 1)` (or
`sin(πγ) > 0`): at `γ = 3 / 2 > 0`, `sin(3π / 2) = -1 < 0` gives `-1`. -/
theorem integral_kernelF_three_halves :
    ∫ θ : ℝ, kernelF (3 / 2) θ / (2 * Real.pi) = -1 := by
  have hsin : Real.sin (Real.pi * (3 / 2)) = -1 := by
    rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hne : Real.sin (Real.pi * (3 / 2)) ≠ 0 := by rw [hsin]; norm_num
  rw [integral_kernelF (3 / 2) hne, hsin]
  norm_num

end Papers.arxiv_2205_10905

end

end
