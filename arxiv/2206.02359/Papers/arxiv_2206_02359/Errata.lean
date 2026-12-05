module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_02359.NumericalScheme
public import Papers.arxiv_2206_02359.SphericalBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2206_02359.FbmIntegral

/-!
# Verified Source Discrepancy Counterexamples and Repairs for `arXiv:2206.02359v1`

This module formalizes compiling counterexamples on genuine carriers and sharp repairs for three
mathematical discrepancies in compiled `new.tex`
(`arXiv:2206.02359v1`):

1. **Equation (2.1) (`new.tex:117-123`) — omitted `(H - 1/2)` factor in the singular-regime
   transfer operator**: `paperEq21Op` omits the factor `(H - 1 / 2)` before the second integral
   `∫ u in s..t, (φ u - φ s) * c_H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)`, whereas
   `correctedEq21Op` restores it. For `H = 1 / 4`, `t = 1`, `φ = id`, and every `s ∈ (0, 1)`,
   `(correctedEq21Op (1 / 4) 1 id s) ^ 2 < (paperEq21Op (1 / 4) 1 id s) ^ 2`.
2. **Proof of Theorem 4.1 (`new.tex:355`) — second derivative `φₙ''(τ)` and monotonicity of
   `φₙ'(τ)`**: differentiating `φₙ'(τ) = λₙ a(τ) φₙ(τ)` yields
   `truePhiSecondDeriv = λₙ a'(τ) φₙ(τ) + λₙ² a(τ)² φₙ(τ)`, whereas `paperPhiSecondDeriv` omits
   `a'(τ)`. For `R₀ = π`, `T = 1`, `n = 0`, and uniformly elliptic `a(τ) = 1 + exp(-5 τ) ∈ [1, 2]`,
   `truePhiSecondDeriv` is `-φ₀ 0 < 0` at `τ = 0` while `paperPhiSecondDeriv` is `5 * φ₀ 0 > 0`,
   and `φ₀' (1 / 5) < φ₀' 0`, refuting monotonicity of `φ₀'` on `[0, 1]`.
3. **Equation (1.1) (`new.tex:76`) and Section 5 (`new.tex:554`) — spherical Laplacian typo and
   boundary elliptic degeneracy**: `radial_laplacian_eigenfun` in
   `Papers.arxiv_2206_02359.SphericalBasis` verifies the repaired radial Laplacian
   `ωₙ''(r) + (2 / r) ωₙ'(r) = -λₙ ωₙ(r)`, while `erratum_eq11_radial_laplacian_mismatch` rules out
   the unprimed `(2 / r) ωₙ(r)` term on `(0, R₀)`. For Section 5's choice `a(t) = t ^ 2`,
   `a 0 = 0` violates uniform ellipticity `0 < a₀ ≤ a(t)` on `[0, 1]`, while
   `0 < a (timeNode 1 M M)` holds at the positive terminal grid node `timeNode 1 M M = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2206_02359

/-! ### 1. Equation (2.1): omitted `(H - 1/2)` factor in the singular-regime transfer operator -/

/-- Euler Beta integral `β(1 - 2H, H + 1 / 2) = ∫ t in 0..1, t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2)`
from Eq (2.1) of `arXiv:2206.02359v1`. -/
def eq21Beta (H : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2)

/-- Normalization constant `c_H = √(2 H / ((1 - 2 H) * β(1 - 2H, H + 1 / 2)))` from Eq (2.1)
of `arXiv:2206.02359v1`. -/
def eq21Coeff (H : ℝ) : ℝ :=
  Real.sqrt (2 * H / ((1 - 2 * H) * eq21Beta H))

/-- Molchan–Golosov kernel `K_H(t, s)` from Eq (2.1) of `arXiv:2206.02359v1`. -/
def eq21Kernel (H t s : ℝ) : ℝ :=
  eq21Coeff H *
    ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
      (H - 1 / 2) * s ^ (1 / 2 - H) * ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))

/-- Uncorrected singular-regime transfer operator inside the braces of Eq (2.1) of
`arXiv:2206.02359v1` (`new.tex:117-123`), omitting `(H - 1 / 2)`
before the second integral. -/
def paperEq21Op (H t : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  eq21Kernel H t s * φ s +
    ∫ u in s..t, (φ u - φ s) * eq21Coeff H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)

/-- Repaired singular-regime transfer operator `(K_H^* φ)(s)` restoring the factor `(H - 1 / 2)`
before the second integral of Eq (2.1) in `arXiv:2206.02359v1`. -/
def correctedEq21Op (H t : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  eq21Kernel H t s * φ s +
    (H - 1 / 2) *
      ∫ u in s..t, (φ u - φ s) * eq21Coeff H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)

private lemma eq21Beta_quarter_pos : 0 < eq21Beta (1 / 4) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 * (1 / 4 : ℝ))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ ((1 / 4 : ℝ) - 1 / 2)) (Set.Icc 0 (1 / 2)) := by
    refine (continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦ Or.inl ?_
    change 1 - t ≠ 0
    linarith [ht.2]
  have hint_left :
      IntervalIntegrable
        (fun t : ℝ ↦ t ^ (-2 * (1 / 4 : ℝ)) * (1 - t) ^ ((1 / 4 : ℝ) - 1 / 2))
        volume 0 (1 / 2) :=
    h1.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ ((1 / 4 : ℝ) - 1 / 2)) volume (1 / 2) 1 := by
    have hr := intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := 1 / 2) (r := (1 / 4 : ℝ) - 1 / 2) (by norm_num)
    have hcomp := hr.comp_sub_left 1
    norm_num at hcomp
    convert hcomp.symm using 2
    norm_num
  have h4 : ContinuousOn (fun t : ℝ ↦ t ^ (-2 * (1 / 4 : ℝ))) (Set.Icc (1 / 2) 1) := by
    refine continuous_id.continuousOn.rpow_const fun t ht ↦ Or.inl ?_
    change t ≠ 0
    linarith [ht.1]
  have hint_right :
      IntervalIntegrable
        (fun t : ℝ ↦ t ^ (-2 * (1 / 4 : ℝ)) * (1 - t) ^ ((1 / 4 : ℝ) - 1 / 2))
        volume (1 / 2) 1 := by
    have hmul := h3.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)])
    simpa only [mul_comm] using hmul
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_left.trans hint_right) ?_
    (by norm_num : (0 : ℝ) < 1)
  intro t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  positivity

private lemma eq21Coeff_quarter_pos : 0 < eq21Coeff (1 / 4) := by
  have hb := eq21Beta_quarter_pos
  exact Real.sqrt_pos.mpr (by positivity)

private lemma eq21Kernel_quarter_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < eq21Kernel (1 / 4) 1 s := by
  have hc := eq21Coeff_quarter_pos
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hint_nn :
      0 ≤ ∫ u in s..1, u ^ ((1 / 4 : ℝ) - 3 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 1 / 2) := by
    refine intervalIntegral.integral_nonneg hs.2.le fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hs0.le.trans hu.1
    have hus : 0 ≤ u - s := sub_nonneg.mpr hu.1
    exact mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hus _)
  have hterm1 : 0 < (1 / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (1 - s) ^ ((1 / 4 : ℝ) - 1 / 2) := by
    positivity
  have hterm2 :
      0 ≤ -((1 / 4 : ℝ) - 1 / 2) * s ^ (1 / 2 - (1 / 4 : ℝ)) *
        ∫ u in s..1, u ^ ((1 / 4 : ℝ) - 3 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 1 / 2) := by
    have hneg : 0 ≤ -((1 / 4 : ℝ) - 1 / 2) := by norm_num
    have hspow : 0 ≤ s ^ (1 / 2 - (1 / 4 : ℝ)) := Real.rpow_nonneg hs0.le _
    exact mul_nonneg (mul_nonneg hneg hspow) hint_nn
  unfold eq21Kernel
  nlinarith

private lemma eq21_second_integral_quarter_id_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ u in s..1,
      (id u - id s) * eq21Coeff (1 / 4) *
        (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2) := by
  have hc := eq21Coeff_quarter_pos
  have hs0 : 0 < s := hs.1
  let g : ℝ → ℝ :=
    fun u ↦ eq21Coeff (1 / 4) * (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ (-1 / 4 : ℝ)
  have hrew : ∀ {u : ℝ}, s < u →
      (id u - id s) * eq21Coeff (1 / 4) *
          (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2) = g u := by
    intro u hu
    have hus : 0 < u - s := sub_pos.mpr hu
    have hpow : (u - s) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2) = (u - s) ^ (-1 / 4 : ℝ) := by
      calc (u - s) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2)
          = (u - s) ^ (1 : ℝ) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2) := by rw [Real.rpow_one]
        _ = (u - s) ^ ((1 : ℝ) + ((1 / 4 : ℝ) - 3 / 2)) := (Real.rpow_add hus _ _).symm
        _ = (u - s) ^ (-1 / 4 : ℝ) := by norm_num
    dsimp only [g, id_eq]
    calc (u - s) * eq21Coeff (1 / 4) *
          (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2)
        = eq21Coeff (1 / 4) * (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) *
            ((u - s) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2)) := by ring
      _ = eq21Coeff (1 / 4) * (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ (-1 / 4 : ℝ) := by
          rw [hpow]
  have hint_g : IntervalIntegrable g volume s 1 := by
    have hr : IntervalIntegrable (fun u : ℝ ↦ (u - s) ^ (-1 / 4 : ℝ)) volume s 1 := by
      have h0 := intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1 - s) (r := (-1 / 4 : ℝ)) (by norm_num)
      simpa using h0.comp_sub_right s
    have hcont :
        ContinuousOn (fun u : ℝ ↦ eq21Coeff (1 / 4) * (u / s) ^ ((1 / 4 : ℝ) - 1 / 2))
          (Set.Icc s 1) := by
      refine continuousOn_const.mul ((continuous_id.div_const s).continuousOn.rpow_const ?_)
      intro u hu
      exact Or.inl (div_pos (hs0.trans_le hu.1) hs0).ne'
    have hmul := hr.mul_continuousOn (by rwa [Set.uIcc_of_le hs.2.le])
    simpa only [g, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hint_f :
      IntervalIntegrable
        (fun u ↦ (id u - id s) * eq21Coeff (1 / 4) *
          (u / s) ^ ((1 / 4 : ℝ) - 1 / 2) * (u - s) ^ ((1 / 4 : ℝ) - 3 / 2))
        volume s 1 := by
    refine hint_g.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hs.2.le] at hu
    exact (hrew hu.1).symm
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_f (fun u hu ↦ ?_) hs.2
  have hus : 0 < u - s := sub_pos.mpr hu.1
  have hu0 : 0 < u := hs0.trans hu.1
  dsimp only [id_eq]
  positivity

/-- **Erratum 1 (`arXiv:2206.02359v1`, `new.tex:117-123`)**:
omitting `(H - 1 / 2)` before the second integral in Eq (2.1) alters the singular-regime transfer
operator and strictly inflates its squared integrand on `(0, 1)`. Specifically, for `H = 1 / 4`,
`t = 1`, `φ = id`, and every `s ∈ (0, 1)`,
`(correctedEq21Op (1 / 4) 1 id s) ^ 2 < (paperEq21Op (1 / 4) 1 id s) ^ 2`. -/
theorem erratum_eq21_counterexample {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (correctedEq21Op (1 / 4) 1 id s) ^ 2 < (paperEq21Op (1 / 4) 1 id s) ^ 2 := by
  have hK := eq21Kernel_quarter_pos hs
  have hI := eq21_second_integral_quarter_id_pos hs
  have hs0 : 0 < s := hs.1
  have hA : 0 < eq21Kernel (1 / 4) 1 s * id s := mul_pos hK hs0
  dsimp only [correctedEq21Op, paperEq21Op]
  nlinarith

/-! ### 2. Proof of Theorem 4.1: derivative formula for `φₙ''(τ)` and monotonicity of `φₙ'(τ)` -/

/-- Modal exponential decay factor `φₙ(τ) = exp(-λₙ ∫ τ..T, a s)` from the proof of Theorem 4.1
in `arXiv:2206.02359v1` (`new.tex:324`). -/
def modalDecay (a : ℝ → ℝ) (R₀ T : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  Real.exp (-eigenvalue R₀ n * ∫ s in τ..T, a s)

/-- First derivative `φₙ'(τ) = λₙ a(τ) φₙ(τ)` of `modalDecay a R₀ T n`
in `arXiv:2206.02359v1` (`new.tex:355`). -/
def modalDecayDeriv (a : ℝ → ℝ) (R₀ T : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  eigenvalue R₀ n * a τ * modalDecay a R₀ T n τ

/-- Uncorrected second derivative formula `φₙ''(τ) = λₙ φₙ(τ) + λₙ² a(τ)² φₙ(τ)` stated in the
proof of Theorem 4.1 in `arXiv:2206.02359v1` (`new.tex:355`),
omitting `a'(τ)`. -/
def paperPhiSecondDeriv
    (a : ℝ → ℝ) (R₀ _t : ℝ) (n : ℕ) (φₙ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  eigenvalue R₀ n * φₙ τ + (eigenvalue R₀ n) ^ 2 * (a τ) ^ 2 * φₙ τ

/-- Repaired second derivative formula `φₙ''(τ) = λₙ a'(τ) φₙ(τ) + λₙ² a(τ)² φₙ(τ)` obtained by
differentiating `φₙ'(τ) = λₙ a(τ) φₙ(τ)` via the product rule. -/
def truePhiSecondDeriv
    (a a' : ℝ → ℝ) (R₀ _t : ℝ) (n : ℕ) (φₙ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  eigenvalue R₀ n * a' τ * φₙ τ + (eigenvalue R₀ n) ^ 2 * (a τ) ^ 2 * φₙ τ

/-- Differentiability of `modalDecay a R₀ T n` for continuous `a`: its derivative is
`modalDecayDeriv a R₀ T n τ = λₙ a(τ) φₙ(τ)`. -/
theorem hasDerivAt_modalDecay {a : ℝ → ℝ} (ha : Continuous a) (R₀ T : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (modalDecay a R₀ T n) (modalDecayDeriv a R₀ T n τ) τ := by
  have hint_deriv : HasDerivAt (fun x ↦ ∫ s in T..x, a s) (a τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable T τ)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hneg_deriv : HasDerivAt (fun x ↦ ∫ s in x..T, a s) (-a τ) τ := by
    have heq : (fun x ↦ ∫ s in x..T, a s) = fun x ↦ -(∫ s in T..x, a s) :=
      funext fun x ↦ intervalIntegral.integral_symm T x
    rw [heq]
    exact hint_deriv.neg
  have hexp_arg : HasDerivAt (fun x ↦ -eigenvalue R₀ n * ∫ s in x..T, a s)
      (eigenvalue R₀ n * a τ) τ := by
    simpa [neg_mul, mul_neg] using hneg_deriv.const_mul (-eigenvalue R₀ n)
  have hcomp := (Real.hasDerivAt_exp (-eigenvalue R₀ n * ∫ s in τ..T, a s)).comp τ hexp_arg
  change HasDerivAt (modalDecay a R₀ T n)
    (Real.exp (-eigenvalue R₀ n * ∫ s in τ..T, a s) * (eigenvalue R₀ n * a τ)) τ at hcomp
  convert hcomp using 1
  dsimp only [modalDecayDeriv, modalDecay]
  ring

/-- Second derivative of `modalDecay a R₀ T n` for differentiable `a`: the derivative of
`modalDecayDeriv a R₀ T n` at `τ` equals
`truePhiSecondDeriv a a' R₀ T n (modalDecay a R₀ T n) τ`. -/
theorem hasDerivAt_modalDecayDeriv {a a' : ℝ → ℝ} (ha : Continuous a)
    (ha' : ∀ x, HasDerivAt a (a' x) x) (R₀ T : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (modalDecayDeriv a R₀ T n)
      (truePhiSecondDeriv a a' R₀ T n (modalDecay a R₀ T n) τ) τ := by
  have h1 : HasDerivAt (fun x ↦ eigenvalue R₀ n * a x) (eigenvalue R₀ n * a' τ) τ :=
    (ha' τ).const_mul (eigenvalue R₀ n)
  have h2 := hasDerivAt_modalDecay ha R₀ T n τ
  convert h1.mul h2 using 1
  · ext x; rfl
  · dsimp only [truePhiSecondDeriv, modalDecayDeriv]
    ring

private lemma exp_neg_one_bounds :
    (5764801 / 16777216 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 3125 / 7776 := by
  constructor
  · have h1 : (7 / 8 : ℝ) < Real.exp (-1 / 8) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 8 : ℝ) ≠ 0)]
    have h2 : ((7 / 8 : ℝ)) ^ 8 < (Real.exp (-1 / 8)) ^ 8 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  · have h1 : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    have h2 : ((6 / 5 : ℝ)) ^ 5 < (Real.exp (1 / 5)) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h3]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma exp_third_lt : Real.exp (1 / 3) < 20736 / 14641 := by
  have h1 : (11 / 12 : ℝ) < Real.exp (-1 / 12) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 12 : ℝ) ≠ 0)]
  have h2 : ((11 / 12 : ℝ)) ^ 4 < (Real.exp (-1 / 12)) ^ 4 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  have h3 : Real.exp (1 / 3) = (Real.exp (-1 / 3))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [h3]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma modalDecayDeriv_step_lt {R₀ : ℝ} {n : ℕ} (hlam : 0 < eigenvalue R₀ n)
    {c : ℝ} (hc_ge : 5 * eigenvalue R₀ n ≤ c) :
    let a : ℝ → ℝ := fun τ ↦ 1 + Real.exp (-c * τ)
    let φₙ' : ℝ → ℝ := modalDecayDeriv a R₀ 1 n
    φₙ' (1 / c) < φₙ' 0 := by
  intro a φₙ'
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have ha_cont : Continuous a := by fun_prop
  have ha0 : a 0 = 2 := by simp [a]; norm_num
  have ha1c : a (1 / c) = 1 + Real.exp (-1) := by
    dsimp only [a]
    congr 1
    field_simp [hc_ne]
  have hsplit : (∫ s in (0 : ℝ)..(1 : ℝ), a s) =
      (∫ s in (0 : ℝ)..(1 / c), a s) + ∫ s in (1 / c)..(1 : ℝ), a s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (ha_cont.intervalIntegrable 0 (1 / c)) (ha_cont.intervalIntegrable (1 / c) 1)).symm
  have hint_01c : (∫ s in (0 : ℝ)..(1 / c), a s) = (2 - Real.exp (-1)) / c := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / c),
        HasDerivAt (fun s : ℝ ↦ s - Real.exp (-c * s) / c) (a x) x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s) / c)
          (Real.exp (-c * x) * (-c) / c) x :=
        ((Real.hasDerivAt_exp (-c * x)).comp x h1).div_const c
      convert (hasDerivAt_id x).sub h2 using 1
      · ext s
        simp only [Pi.sub_apply, id_eq]
      · dsimp only [a]
        field_simp [hc_ne]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ha_cont.intervalIntegrable 0 (1 / c))]
    have harg : -c * (1 / c) = -1 := by field_simp [hc_ne]
    simp only [mul_zero, Real.exp_zero, zero_sub, harg]
    ring
  let φₙ : ℝ → ℝ := modalDecay a R₀ 1 n
  have hφₙ_rel : φₙ 0 = Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) * φₙ (1 / c) := by
    dsimp only [φₙ, modalDecay]
    rw [hsplit, hint_01c, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_neg_one_bounds
  have hnum_pos : 0 < 2 - Real.exp (-1) := by linarith
  have hexp_arg_lt : eigenvalue R₀ n * ((2 - Real.exp (-1)) / c) < 1 / 3 := by
    have h1 : eigenvalue R₀ n * (2 - Real.exp (-1)) ≤ (c / 5) * (2 - Real.exp (-1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnum_pos.le
    have h2 : (2 - Real.exp (-1)) / 5 < 1 / 3 := by linarith
    calc eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)
        = (eigenvalue R₀ n * (2 - Real.exp (-1))) / c := by ring
      _ ≤ ((c / 5) * (2 - Real.exp (-1))) / c := div_le_div_of_nonneg_right h1 hc_pos.le
      _ = (2 - Real.exp (-1)) / 5 := by field_simp [hc_ne]
      _ < 1 / 3 := h2
  have hexp_fac_lt : Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)) < 20736 / 14641 :=
    (Real.exp_lt_exp.mpr hexp_arg_lt).trans exp_third_lt
  have hprod_lt :
      (1 + Real.exp (-1)) * Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)) < 2 := by
    have h1 : 1 + Real.exp (-1) < 10901 / 7776 := by linarith
    calc (1 + Real.exp (-1)) * Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))
        < (10901 / 7776) * (20736 / 14641) :=
          mul_lt_mul'' h1 hexp_fac_lt (by positivity) (Real.exp_pos _).le
      _ < 2 := by norm_num
  have hφₙ1c_pos : 0 < φₙ (1 / c) := Real.exp_pos _
  have hmul1 :
      (1 + Real.exp (-1)) * Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)) * φₙ (1 / c) <
        2 * φₙ (1 / c) :=
    mul_lt_mul_of_pos_right hprod_lt hφₙ1c_pos
  have hepos : 0 < Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) := Real.exp_pos _
  have hstep := mul_lt_mul_of_pos_left hmul1 hepos
  have hlhs :
      Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) *
          ((1 + Real.exp (-1)) * Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)) *
            φₙ (1 / c)) =
        (1 + Real.exp (-1)) * φₙ (1 / c) := by
    calc Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) *
          ((1 + Real.exp (-1)) * Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c)) *
            φₙ (1 / c))
        = (1 + Real.exp (-1)) *
            (Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) *
              Real.exp (eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) * φₙ (1 / c) := by ring
      _ = (1 + Real.exp (-1)) * 1 * φₙ (1 / c) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = (1 + Real.exp (-1)) * φₙ (1 / c) := by ring
  have hratio : (1 + Real.exp (-1)) * φₙ (1 / c) < 2 * φₙ 0 := by
    rw [hlhs] at hstep
    calc (1 + Real.exp (-1)) * φₙ (1 / c)
        < Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) * (2 * φₙ (1 / c)) := hstep
      _ = 2 * (Real.exp (-(eigenvalue R₀ n * ((2 - Real.exp (-1)) / c))) * φₙ (1 / c)) := by ring
      _ = 2 * φₙ 0 := by rw [← hφₙ_rel]
  dsimp only [φₙ', modalDecayDeriv]
  change eigenvalue R₀ n * a (1 / c) * φₙ (1 / c) < eigenvalue R₀ n * a 0 * φₙ 0
  rw [ha0, ha1c, mul_assoc (eigenvalue R₀ n), mul_assoc (eigenvalue R₀ n)]
  exact mul_lt_mul_of_pos_left hratio hlam

/-- **Erratum 2a (`arXiv:2206.02359v1`, `new.tex:355`,
general `(R₀, n)` form)**: for every radius `R₀ > 0` and mode `n : ℕ` with `λₙ = eigenvalue R₀ n`,
the smooth uniformly elliptic diffusivity `a(τ) = 1 + exp(-(5 λₙ + 1) τ) ∈ [1, 2]` satisfies
`truePhiSecondDeriv a a' R₀ 1 n φₙ 0 < 0 < paperPhiSecondDeriv a R₀ 1 n φₙ 0` and
`φₙ' (1 / (5 λₙ + 1)) < φₙ' 0`, refuting monotonicity of `φₙ'` on `[0, 1]`. -/
theorem erratum_thm41_phiSecondDeriv_general {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    let lam := eigenvalue R₀ n
    let c := 5 * lam + 1
    let a : ℝ → ℝ := fun τ ↦ 1 + Real.exp (-c * τ)
    let a' : ℝ → ℝ := fun τ ↦ -c * Real.exp (-c * τ)
    let φₙ : ℝ → ℝ := modalDecay a R₀ 1 n
    let φₙ' : ℝ → ℝ := modalDecayDeriv a R₀ 1 n
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 ≤ a τ ∧ a τ ≤ 2) ∧
      truePhiSecondDeriv a a' R₀ 1 n φₙ 0 < 0 ∧
      0 < paperPhiSecondDeriv a R₀ 1 n φₙ 0 ∧
      φₙ' (1 / c) < φₙ' 0 ∧
      ¬ MonotoneOn φₙ' (Set.Icc 0 1) := by
  intro lam c a a' φₙ φₙ'
  have hlam : 0 < lam := eigenvalue_pos hR₀ n
  have hc_gt : 1 < c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have ha0 : a 0 = 2 := by simp [a]; norm_num
  have ha'0 : a' 0 = -c := by simp [a']
  have hφₙ_pos : 0 < φₙ 0 := Real.exp_pos _
  have htrue0 : truePhiSecondDeriv a a' R₀ 1 n φₙ 0 < 0 := by
    have heq : truePhiSecondDeriv a a' R₀ 1 n φₙ 0 = -(lam ^ 2 + lam) * φₙ 0 := by
      dsimp only [truePhiSecondDeriv]
      change lam * a' 0 * φₙ 0 + lam ^ 2 * (a 0) ^ 2 * φₙ 0 = -(lam ^ 2 + lam) * φₙ 0
      rw [ha0, ha'0]
      dsimp only [c]
      ring
    rw [heq]
    exact mul_neg_of_neg_of_pos (by nlinarith) hφₙ_pos
  have hpaper0 : 0 < paperPhiSecondDeriv a R₀ 1 n φₙ 0 := by
    have heq : paperPhiSecondDeriv a R₀ 1 n φₙ 0 = (lam + 4 * lam ^ 2) * φₙ 0 := by
      dsimp only [paperPhiSecondDeriv]
      change lam * φₙ 0 + lam ^ 2 * (a 0) ^ 2 * φₙ 0 = (lam + 4 * lam ^ 2) * φₙ 0
      rw [ha0]
      ring
    rw [heq]
    positivity
  have hstep := modalDecayDeriv_step_lt hlam (c := c) (by dsimp only [c]; linarith)
  refine ⟨fun τ hτ ↦ ?_, htrue0, hpaper0, hstep, fun hmono ↦ ?_⟩
  · dsimp only [a]
    have hexp_pos : 0 < Real.exp (-c * τ) := Real.exp_pos _
    have hexp_le : Real.exp (-c * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)
    exact ⟨by linarith, by linarith⟩
  · have hmem1 : 1 / c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one hc_pos.le, (div_le_one hc_pos).mpr hc_gt.le⟩
    have hle := hmono ⟨le_rfl, zero_le_one⟩ hmem1 (div_nonneg zero_le_one hc_pos.le)
    exact not_le_of_gt hstep hle

/-- **Erratum 2b (`arXiv:2206.02359v1`, `new.tex:355`,
explicit `R₀ = π, n = 0` form)**: for `R₀ = Real.pi`, `T = 1`, mode `n = 0`, `λ₀ = eigenvalue π 0`,
`c = 5 * λ₀ + 1`, and `a(τ) = 1 + exp(-c τ) ∈ [1, 2]`, `truePhiSecondDeriv` at `τ = 0` equals
`-(λ₀² + λ₀) * φ₀ 0 < 0` whereas `paperPhiSecondDeriv` equals `(λ₀ + 4 * λ₀²) * φ₀ 0 > 0`, and
`φ₀' (1 / c) < φ₀' 0`. -/
theorem erratum_thm41_phiSecondDeriv_counterexample :
    let lam := eigenvalue Real.pi 0
    let c := 5 * lam + 1
    let a : ℝ → ℝ := fun τ ↦ 1 + Real.exp (-c * τ)
    let a' : ℝ → ℝ := fun τ ↦ -c * Real.exp (-c * τ)
    let φ₀ : ℝ → ℝ := modalDecay a Real.pi 1 0
    let φ₀' : ℝ → ℝ := modalDecayDeriv a Real.pi 1 0
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 ≤ a τ ∧ a τ ≤ 2) ∧
      truePhiSecondDeriv a a' Real.pi 1 0 φ₀ 0 = -(lam ^ 2 + lam) * φ₀ 0 ∧
      truePhiSecondDeriv a a' Real.pi 1 0 φ₀ 0 < 0 ∧
      paperPhiSecondDeriv a Real.pi 1 0 φ₀ 0 = (lam + 4 * lam ^ 2) * φ₀ 0 ∧
      0 < paperPhiSecondDeriv a Real.pi 1 0 φ₀ 0 ∧
      φ₀' (1 / c) < φ₀' 0 ∧
      ¬ MonotoneOn φ₀' (Set.Icc 0 1) := by
  intro lam c a a' φ₀ φ₀'
  obtain ⟨hbnd, htrue_lt, hpaper_gt, hstep, hnotmono⟩ :=
    erratum_thm41_phiSecondDeriv_general Real.pi_pos 0
  have ha0 : a 0 = 2 := by simp [a]; norm_num
  have ha'0 : a' 0 = -c := by simp [a']
  have htrue0 : truePhiSecondDeriv a a' Real.pi 1 0 φ₀ 0 = -(lam ^ 2 + lam) * φ₀ 0 := by
    dsimp only [truePhiSecondDeriv]
    change lam * a' 0 * φ₀ 0 + lam ^ 2 * (a 0) ^ 2 * φ₀ 0 = -(lam ^ 2 + lam) * φ₀ 0
    rw [ha0, ha'0]
    dsimp only [c]
    ring
  have hpaper0 : paperPhiSecondDeriv a Real.pi 1 0 φ₀ 0 = (lam + 4 * lam ^ 2) * φ₀ 0 := by
    dsimp only [paperPhiSecondDeriv]
    change lam * φ₀ 0 + lam ^ 2 * (a 0) ^ 2 * φ₀ 0 = (lam + 4 * lam ^ 2) * φ₀ 0
    rw [ha0]
    ring
  exact ⟨hbnd, htrue0, htrue_lt, hpaper0, hpaper_gt, hstep, hnotmono⟩

/-! ### 3. Equation (1.1) and Section 5: spherical Laplacian typo and boundary degeneracy -/

/-- **Erratum 3a (`arXiv:2206.02359v1`, `new.tex:76`)**:
Eq (1.1) writes `u_rr(r, t) + (2 / r) u(r, t)` instead of `u_rr(r, t) + (2 / r) u_r(r, t)`. While
`radial_laplacian_eigenfun` verifies `ωₙ''(r) + (2 / r) ωₙ'(r) = -λₙ ωₙ(r)`, the unprimed
formula cannot hold on `(0, R₀)` for any radius `R₀ > 0` and any Dirichlet mode `n : ℕ`. -/
theorem erratum_eq11_radial_laplacian_mismatch {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    ¬ ∀ r ∈ Set.Ioo (0 : ℝ) R₀,
      deriv (deriv (eigenfun R₀ n)) r + (2 / r) * eigenfun R₀ n r =
        -eigenvalue R₀ n * eigenfun R₀ n r := by
  intro hfalse
  have hlam : 0 < eigenvalue R₀ n := eigenvalue_pos hR₀ n
  have hderiv_eq : ∀ r ∈ Set.Ioo (0 : ℝ) R₀,
      deriv (eigenfun R₀ n) r = eigenfun R₀ n r := by
    intro r hr
    have htrue := radial_laplacian_eigenfun R₀ n hr.1
    have hbad := hfalse r hr
    have h2r : 2 / r ≠ 0 := div_ne_zero two_ne_zero hr.1.ne'
    have hdiff : (2 / r) * (deriv (eigenfun R₀ n) r - eigenfun R₀ n r) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2r)
  have hvanish_ioo : ∀ r ∈ Set.Ioo (0 : ℝ) R₀, eigenfun R₀ n r = 0 := by
    intro r hr
    have hev : deriv (eigenfun R₀ n) =ᶠ[nhds r] eigenfun R₀ n := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      exact hderiv_eq x hx
    have hd2 : deriv (deriv (eigenfun R₀ n)) r = eigenfun R₀ n r := by
      rw [hev.deriv_eq, hderiv_eq r hr]
    have hbad := hfalse r hr
    rw [hd2] at hbad
    have hpos : 0 < 1 + 2 / r + eigenvalue R₀ n := by
      have : 0 < 2 / r := div_pos two_pos hr.1
      linarith
    have hmul0 : (1 + 2 / r + eigenvalue R₀ n) * eigenfun R₀ n r = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
  have hvanish_ioc : ∀ r ∈ Set.Ioc (0 : ℝ) R₀, eigenfun R₀ n r = 0 := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact eigenfun_right hR₀ n
    · exact hvanish_ioo r ⟨hr.1, hlt⟩
  have hbasis0 : radialHilbertBasis hR₀ n = 0 := by
    apply Lp.ext
    have hae_vol : eigenfun R₀ n =ᵐ[volume.restrict (Set.Ioc 0 R₀)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hvanish_ioc r hr
    have hae_rad : eigenfun R₀ n =ᵐ[radialMeasure R₀] 0 :=
      hae_vol.filter_mono (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [coeFn_radialHilbertBasis hR₀ n, hae_rad,
      Lp.coeFn_zero ℝ 2 (radialMeasure R₀)] with r h1 h2 h3
    rw [h1, h2, h3]
  have hnorm1 : ‖radialHilbertBasis hR₀ n‖ = 1 :=
    (radialHilbertBasis hR₀).orthonormal.norm_eq_one n
  rw [hbasis0, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Diffusion coefficient `a(t) = t ^ 2` chosen in the numerical experiments of Section 5 of
`arXiv:2206.02359v1` (`new.tex:554`). -/
def sec5Diffusivity (t : ℝ) : ℝ :=
  t ^ 2

/-- **Erratum 3b (`arXiv:2206.02359v1`, `new.tex:84, 554`)**:
Section 5 chooses `a(t) = t ^ 2` on `[0, 1]`, which degenerates at `t = 0` (`a 0 = 0`) and
therefore violates the uniform ellipticity assumption `0 < a₀ ≤ a(t)` of Eq (1.1), while
remaining strictly positive at every positive temporal grid node `timeNode 1 M n` (in particular
at the terminal node `timeNode 1 M M = 1`). -/
theorem erratum_sec5_diffusivity_boundary :
    sec5Diffusivity 0 = 0 ∧
      (¬ ∃ a₀ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, a₀ ≤ sec5Diffusivity t) ∧
      (∀ {M : ℕ}, 0 < M → 0 < sec5Diffusivity (timeNode 1 M M)) ∧
      ∀ {M n : ℕ}, 0 < timeNode 1 M n → 0 < sec5Diffusivity (timeNode 1 M n) := by
  refine ⟨by simp [sec5Diffusivity], ?_, ?_, ?_⟩
  · intro ⟨a₀, ha₀, hbound⟩
    have h0 := hbound 0 ⟨le_rfl, zero_le_one⟩
    have hzero : sec5Diffusivity 0 = 0 := by simp [sec5Diffusivity]
    linarith
  · intro M hM
    rw [timeNode_self 1 hM.ne']
    simp [sec5Diffusivity]
  · intro M n hnode
    change 0 < (timeNode 1 M n) ^ 2
    positivity

end Papers.arxiv_2206_02359
