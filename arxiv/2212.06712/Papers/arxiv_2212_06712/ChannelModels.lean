module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hashemi, Beatriz Soret, M. Carmen
   Aguayo-Torres, "Analysis of the Outage Probability of Ground-Based Relaying for Satellite
   Systems", arXiv:2212.06712 (v1), https://arxiv.org/abs/2212.06712. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Shadowed-Rician Satellite Fading Channel and DF Threshold (`arXiv:2212.06712v1`, Section II)

This module formalizes the Shadowed-Rician (SR) satellite-to-relay fading model and the
decode-and-forward (DF) SNR threshold from Section II of Hashemi, Soret, and Aguayo-Torres,
*Analysis of the Outage Probability of Ground-Based Relaying for Satellite Systems*
(`arXiv:2212.06712v1`).

## Main declarations

* `SRChannelParams`: parameter bundle `(m, Ω, σ)` for the integer-shape Shadowed-Rician channel.
* `srAlpha`, `srBeta`, `srA`, `srB`, `srSqPDFKummer`, `srSqPDF`: closed-form and confluent
  hypergeometric (`₁F₁`) probability density functions of `|h_{SR}|²` (Eqs. (3)–(4)).
* `srSqPDFKummer_eq_srSqPDF`: exact equivalence of the `₁F₁` and finite Erlang-mixture forms.
* `srSqPDF_nonneg`, `integral_srSqPDF_eq_one`, `integral_mul_srSqPDF_eq`,
  `srSqPDF_laplaceTransform`: nonnegativity, unit total mass, mean `Ω + 2σ²`, and Laplace
  transform of `f_{|H_{SR}|²}`.
* `srSampleMeasure`, `srBasebandChannel`, `srSqMeasure`, `srAmpPDF`, `srAmpMeasure`,
  `hasLaw_normSq_srBasebandChannel`, `hasLaw_norm_srBasebandChannel`: canonical product probability
  space for `h_{SR} = ζ √Ω e^{jφ} + X + jY` (Eq. (2)) and exact distributional laws of
  `|h_{SR}|²` and `|h_{SR}|` (Eq. (15)).
* `decodingThreshold`, `decodingThreshold_pos`, `decodingThreshold_strictMono_rate`:
  decode-and-forward threshold `η_{th} = 2^{R B} - 1`.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_06712

/-! ### Shadowed-Rician (SR) Channel Parameters and Densities -/

/-- Parameter bundle for an integer-shape Shadowed-Rician (SR) satellite fading channel:
Nakagami specular fading severity `m ≥ 1`, specular average power `Ω > 0`, and diffuse real
component standard deviation `σ > 0` (so diffuse complex power is `2σ²`). -/
structure SRChannelParams where
  /-- Nakagami specular fading severity parameter `m ∈ ℕ` (`m ≥ 1`). -/
  m : ℕ
  /-- Specular component power `Ω > 0`. -/
  Ω : ℝ
  /-- Real/imaginary diffuse Gaussian standard deviation `σ > 0` (complex power `2σ²`). -/
  σ : ℝ
  /-- Integrality and positivity of the Nakagami parameter `m ≥ 1`. -/
  hm : 1 ≤ m
  /-- Strict positivity of specular power `Ω > 0`. -/
  hΩ : 0 < Ω
  /-- Strict positivity of diffuse standard deviation `σ > 0`. -/
  hσ : 0 < σ

namespace SRChannelParams

/-- Strict positivity of `m` as a real number. -/
theorem m_pos (p : SRChannelParams) : (0 : ℝ) < p.m :=
  Nat.cast_pos.mpr p.hm

/-- Strict positivity of the diffuse complex variance `2σ²`. -/
theorem two_sq_σ_pos (p : SRChannelParams) : 0 < 2 * p.σ ^ 2 := by
  positivity [p.hσ]

/-- Strict positivity of `2σ² m + Ω`. -/
@[simp]
theorem denom_pos (p : SRChannelParams) : 0 < 2 * p.σ ^ 2 * p.m + p.Ω := by
  have h1 : 0 < 2 * p.σ ^ 2 * p.m := mul_pos p.two_sq_σ_pos p.m_pos
  linarith [p.hΩ]

end SRChannelParams

/-- Mixture coefficient `α_{SR}(k)` in Eq. (4) of `arXiv:2212.06712v1` (Section II). -/
def srAlpha (p : SRChannelParams) (k : ℕ) : ℝ :=
  ((p.m : ℝ) ^ p.m * (-p.Ω) ^ k * (ascPochhammer ℝ k).eval (1 - (p.m : ℝ))) /
    ((2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) *
      (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (Nat.factorial k : ℝ) ^ 2)

/-- Exponential rate parameter `β_{SR} = 2σ² m / (2σ² (2σ² m + Ω))` in Eq. (4) of
`arXiv:2212.06712v1`. -/
def srBeta (p : SRChannelParams) : ℝ :=
  (2 * p.σ ^ 2 * p.m) / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω))

/-- Simplified expression `β_{SR} = m / (2σ² m + Ω)`. -/
@[simp]
theorem srBeta_eq (p : SRChannelParams) :
    srBeta p = p.m / (2 * p.σ ^ 2 * p.m + p.Ω) := by
  have hσ2 : 2 * p.σ ^ 2 ≠ 0 := p.two_sq_σ_pos.ne'
  rw [srBeta, mul_div_mul_left _ _ hσ2]

/-- Strict positivity of `β_{SR}`. -/
theorem srBeta_pos (p : SRChannelParams) : 0 < srBeta p := by
  rw [srBeta_eq]
  exact div_pos p.m_pos p.denom_pos

/-- Leading normalization constant `A` in the confluent hypergeometric SR density Eq. (3). -/
def srA (p : SRChannelParams) : ℝ :=
  (2 * p.σ ^ 2 * p.m) ^ p.m / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω) ^ p.m)

/-- Strict positivity of `A`. -/
theorem srA_pos (p : SRChannelParams) : 0 < srA p := by
  unfold srA
  positivity [p.two_sq_σ_pos, p.m_pos, p.denom_pos]

/-- Argument scale factor `B` in the confluent hypergeometric SR density Eq. (3). -/
def srB (p : SRChannelParams) : ℝ :=
  p.Ω / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω))

/-- Strict positivity of `B`. -/
theorem srB_pos (p : SRChannelParams) : 0 < srB p := by
  unfold srB
  positivity [p.hΩ, p.two_sq_σ_pos, p.denom_pos]

/-- Confluent hypergeometric (`₁F₁`) PDF of `|h_{SR}|²` from Eq. (3) of `arXiv:2212.06712v1`,
supported on `[0, ∞)`. -/
def srSqPDFKummer (p : SRChannelParams) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    srA p * Real.exp (-x / (2 * p.σ ^ 2)) * (Complex.kummerM p.m 1 (srB p * x)).re
  else 0

/-- Finite-sum Erlang-mixture PDF of `|h_{SR}|²` from Eq. (4) (`\label{pdf_sr_H2}`) of
`arXiv:2212.06712v1`, supported on `[0, ∞)`. -/
def srSqPDF (p : SRChannelParams) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ k ∈ Finset.range p.m, srAlpha p k * x ^ k * Real.exp (-srBeta p * x)
  else 0

/-- Definitional unfolding of `srSqPDF`. -/
theorem srSqPDF_def (p : SRChannelParams) (x : ℝ) :
    srSqPDF p x =
      if 0 ≤ x then
        ∑ k ∈ Finset.range p.m, srAlpha p k * x ^ k * Real.exp (-srBeta p * x)
      else 0 :=
  rfl

private lemma ascPochhammer_one_sub_nat_eq (m k : ℕ) (hk : k < m) :
    (ascPochhammer ℝ k).eval (1 - (m : ℝ)) =
      (-1 : ℝ) ^ k * ((Nat.choose (m - 1) k : ℝ) * (Nat.factorial k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    rw [ascPochhammer_succ_eval, ih hk']
    have hchoose : (Nat.choose (m - 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose (m - 1) k : ℝ) * ((m - 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m - 1) k
    have hsub : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - 1 - k := by
      have hle' : k ≤ m - 1 := Nat.le_sub_one_of_lt hk'
      rw [Nat.cast_sub hle', Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.factorial_succ]
    push_cast
    push_cast at hchoose
    have hmul : ((k : ℝ) + 1) * (Nat.choose (m - 1) (k + 1) : ℝ) =
        (Nat.choose (m - 1) k : ℝ) * ((m : ℝ) - 1 - k) := by
      rw [mul_comm, hchoose, hsub]
    calc
      (-1 : ℝ) ^ k * ((Nat.choose (m - 1) k : ℝ) * (Nat.factorial k : ℝ)) * (1 - (m : ℝ) + k)
        = (-1 : ℝ) ^ (k + 1) *
            (((Nat.choose (m - 1) k : ℝ) * ((m : ℝ) - 1 - k)) * (Nat.factorial k : ℝ)) := by
          rw [pow_succ]; ring
      _ = (-1 : ℝ) ^ (k + 1) *
            (((k : ℝ) + 1) * (Nat.choose (m - 1) (k + 1) : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [hmul]
      _ = (-1 : ℝ) ^ (k + 1) *
            ((Nat.choose (m - 1) (k + 1) : ℝ) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ))) := by
          ring

/-- Closed-form binomial representation of `srAlpha p k` for `0 ≤ k < m`, showing every mixture
weight is strictly positive. -/
theorem srAlpha_eq_choose (p : SRChannelParams) {k : ℕ} (hk : k < p.m) :
    srAlpha p k =
      ((p.m : ℝ) ^ p.m * p.Ω ^ k * (Nat.choose (p.m - 1) k : ℝ)) /
        ((2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) *
          (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (Nat.factorial k : ℝ)) := by
  unfold srAlpha
  rw [ascPochhammer_one_sub_nat_eq p.m k hk]
  have hneg : (-p.Ω) ^ k = (-1 : ℝ) ^ k * p.Ω ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hneg]
  field_simp
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Every mixture coefficient `α_{SR}(k)` for `k < m` is strictly positive. -/
theorem srAlpha_pos (p : SRChannelParams) {k : ℕ} (hk : k < p.m) : 0 < srAlpha p k := by
  rw [srAlpha_eq_choose p hk]
  have hch : 0 < (Nat.choose (p.m - 1) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_sub_one_of_lt hk))
  have hzpow : 0 < (2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) :=
    zpow_pos p.two_sq_σ_pos _
  have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity [p.m_pos, p.hΩ, hch, hzpow, p.denom_pos, hfac]

/-- Every mixture coefficient `α_{SR}(k)` is nonnegative. -/
theorem srAlpha_nonneg (p : SRChannelParams) (k : ℕ) : 0 ≤ srAlpha p k := by
  by_cases hk : k < p.m
  · exact (srAlpha_pos p hk).le
  · have hm := p.hm
    have hlt : p.m - 1 < k := by omega
    have h0 : (ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨p.m - 1, hlt, by rw [Nat.cast_sub p.hm, Nat.cast_one]; ring⟩
    simp [srAlpha, h0]

/-- Equivalence between the confluent hypergeometric SR density Eq. (3) and the finite
Erlang-mixture SR density Eq. (4) (`\label{pdf_sr_H2}`) on `[0, ∞)`, via Kummer's first
transformation `M(m, 1, z) = e^z M(1 - m, 1, -z)`. -/
theorem srSqPDFKummer_eq_srSqPDF (p : SRChannelParams) (x : ℝ) :
    srSqPDFKummer p x = srSqPDF p x := by
  by_cases hx : 0 ≤ x
  swap
  · simp [srSqPDFKummer, srSqPDF, hx]
  simp only [srSqPDFKummer, srSqPDF, hx, ↓reduceIte]
  have hkummer := Complex.kummerM_kummer_transform (p.m : ℂ) (b := (1 : ℂ))
    (fun n : ℕ ↦ by
      have h1n : (1 : ℂ) + (n : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h1n]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    (srB p * x : ℂ)
  have h1m : (1 : ℂ) - (p.m : ℂ) = -(((p.m - 1 : ℕ) : ℂ)) := by
    rw [Nat.cast_sub p.hm, Nat.cast_one]
    ring
  have hpoly := Polynomial.kummerM_neg_natCast_eq_sum (p.m - 1) (1 : ℂ) (-(srB p * x : ℂ))
  rw [Nat.sub_add_cancel p.hm] at hpoly
  rw [hkummer, h1m, hpoly]
  have hpoch1 : ∀ k : ℕ, (ascPochhammer ℂ k).eval (1 : ℂ) = (Nat.factorial k : ℂ) := by
    intro k
    simp
  have hp : ∀ k : ℕ, (ascPochhammer ℂ k).eval ((1 : ℂ) - (p.m : ℂ)) =
      (((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast
      ring
  have hsum_eq : (∑ k ∈ Finset.range p.m,
      ((ascPochhammer ℂ k).eval (-(((p.m - 1 : ℕ) : ℂ))) /
        ((ascPochhammer ℂ k).eval (1 : ℂ) * (Nat.factorial k : ℂ))) *
      (-(srB p * x : ℂ)) ^ k).re =
      ∑ k ∈ Finset.range p.m,
        ((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) / (Nat.factorial k : ℝ) ^ 2) *
          (-(srB p * x)) ^ k := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpoch1 k, ← h1m]
    have hcast :
        (((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) / (Nat.factorial k : ℝ) ^ 2 *
          (-(srB p * x)) ^ k : ℝ) : ℂ) =
        ((ascPochhammer ℂ k).eval ((1 : ℂ) - (p.m : ℂ)) /
          ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ))) * (-(srB p * x : ℂ)) ^ k := by
      rw [hp k]
      push_cast
      ring
    rw [← hcast, Complex.ofReal_re]
  have hexp_mul :
      (Complex.exp (srB p * x : ℂ) *
        ∑ k ∈ Finset.range p.m,
          ((ascPochhammer ℂ k).eval (-(((p.m - 1 : ℕ) : ℂ))) /
            ((ascPochhammer ℂ k).eval (1 : ℂ) * (Nat.factorial k : ℂ))) *
          (-(srB p * x : ℂ)) ^ k).re =
      Real.exp (srB p * x) *
        (∑ k ∈ Finset.range p.m,
          ((ascPochhammer ℂ k).eval (-(((p.m - 1 : ℕ) : ℂ))) /
            ((ascPochhammer ℂ k).eval (1 : ℂ) * (Nat.factorial k : ℂ))) *
          (-(srB p * x : ℂ)) ^ k).re := by
    have hexp_re : Complex.exp (srB p * x : ℂ) = ((Real.exp (srB p * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hexp_re, Complex.re_ofReal_mul]
  rw [hexp_mul, hsum_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp_comb : Real.exp (-x / (2 * p.σ ^ 2)) * Real.exp (srB p * x) =
      Real.exp (-srBeta p * x) := by
    rw [← Real.exp_add]
    congr 1
    have hσ2 : 2 * p.σ ^ 2 ≠ 0 := p.two_sq_σ_pos.ne'
    have hden : 2 * p.σ ^ 2 * p.m + p.Ω ≠ 0 := p.denom_pos.ne'
    unfold srB
    rw [srBeta_eq]
    field_simp [p.hσ.ne', two_ne_zero, hσ2, hden]
    ring
  have hcoeff : srA p * ((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) /
      (Nat.factorial k : ℝ) ^ 2 * (-(srB p * x)) ^ k) = srAlpha p k * x ^ k := by
    have hσ2 : 2 * p.σ ^ 2 ≠ 0 := p.two_sq_σ_pos.ne'
    have hden : 2 * p.σ ^ 2 * p.m + p.Ω ≠ 0 := p.denom_pos.ne'
    unfold srA srB srAlpha
    have hzpow : (2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) =
        (2 * p.σ ^ 2) ^ (k + 1) / (2 * p.σ ^ 2) ^ p.m := by
      have h1 : (k : ℤ) - (p.m : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - (p.m : ℤ) := by
        push_cast; ring
      rw [h1, zpow_sub₀ hσ2, zpow_natCast, zpow_natCast]
    have hnegB : (-(p.Ω / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω)) * x)) ^ k =
        (-p.Ω) ^ k / ((2 * p.σ ^ 2) ^ k * (2 * p.σ ^ 2 * p.m + p.Ω) ^ k) * x ^ k := by
      rw [show -(p.Ω / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω)) * x) =
          ((-p.Ω) / (2 * p.σ ^ 2 * (2 * p.σ ^ 2 * p.m + p.Ω))) * x by ring,
        mul_pow, div_pow, mul_pow]
    rw [hzpow, hnegB, mul_pow]
    field_simp [p.hσ.ne', two_ne_zero, hσ2, hden]
    ring
  calc
    srA p * Real.exp (-x / (2 * p.σ ^ 2)) *
        (Real.exp (srB p * x) *
          ((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) / (Nat.factorial k : ℝ) ^ 2 *
            (-(srB p * x)) ^ k))
      = (srA p * ((ascPochhammer ℝ k).eval (1 - (p.m : ℝ)) / (Nat.factorial k : ℝ) ^ 2 *
          (-(srB p * x)) ^ k)) *
          (Real.exp (-x / (2 * p.σ ^ 2)) * Real.exp (srB p * x)) := by ring
    _ = srAlpha p k * x ^ k * Real.exp (-srBeta p * x) := by rw [hcoeff, hexp_comb]

/-- Nonnegativity of `srSqPDF p x` for all `x : ℝ`. -/
theorem srSqPDF_nonneg (p : SRChannelParams) (x : ℝ) : 0 ≤ srSqPDF p x := by
  by_cases hx : 0 ≤ x
  · simp only [srSqPDF, hx, ↓reduceIte]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (srAlpha_nonneg p k) (pow_nonneg hx k)) (Real.exp_pos _).le
  · simp [srSqPDF, hx]

/-- Strict positivity of `srSqPDF p x` for `0 < x`. -/
theorem srSqPDF_pos_of_pos (p : SRChannelParams) {x : ℝ} (hx : 0 < x) :
    0 < srSqPDF p x := by
  simp only [srSqPDF, hx.le, ↓reduceIte]
  refine Finset.sum_pos' (fun k _ ↦
    mul_nonneg (mul_nonneg (srAlpha_nonneg p k) (pow_nonneg hx.le k)) (Real.exp_pos _).le)
    ⟨0, Finset.mem_range.mpr p.hm, ?_⟩
  exact mul_pos (mul_pos (srAlpha_pos p p.hm) (pow_pos hx 0)) (Real.exp_pos _)

/-- `srSqPDF p` vanishes on `(-∞, 0)`. -/
@[simp]
theorem srSqPDF_of_neg (p : SRChannelParams) {x : ℝ} (hx : x < 0) :
    srSqPDF p x = 0 := by
  simp [srSqPDF, not_le.mpr hx]

/-- Measurability of `srSqPDF p`. -/
theorem measurable_srSqPDF (p : SRChannelParams) : Measurable (srSqPDF p) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact ((measurable_const.mul (measurable_id.pow_const k)).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)))

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (Set.Ioi 0) volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) volume) :
    ∫ x in Set.Ioi (0 : ℝ), (∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (h a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum' s f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Continuity of `srSqPDF p` on `[0, ∞)`. -/
theorem continuousOn_srSqPDF_Ici (p : SRChannelParams) :
    ContinuousOn (srSqPDF p) (Set.Ici 0) := by
  have hcont : Continuous fun x : ℝ ↦
      ∑ k ∈ Finset.range p.m, srAlpha p k * x ^ k * Real.exp (-srBeta p * x) := by
    refine continuous_finset_sum' _ _ fun k _ ↦ ?_
    exact (continuous_const.mul (continuous_pow k)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact hcont.continuousOn.congr fun x hx ↦ ite_eq_left hx

/-- Exact exponential-monomial integral `∫_0^∞ x^k e^{-r x} dx = k! / r^{k+1}` for `r > 0`. -/
theorem integral_pow_mul_exp_neg_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-r * x) =
      (Nat.factorial k : ℝ) / r ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-r * x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(r * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  have hgam : Real.Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial k
  rw [hcongr, h, hgam, ← Nat.cast_add_one, Real.rpow_natCast]
  ring

/-- Integrability of `x ↦ x^k e^{-r x}` on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-r * x)) (Set.Ioi 0) volume := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 hr
  have hgam := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hk1 hr
    (fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hc0 : r ^ ((k + 1 : ℕ) : ℝ) / Real.Gamma ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.Gamma_pos_of_pos hk1).ne'
  refine (hgam.const_mul (r ^ ((k + 1 : ℕ) : ℝ) / Real.Gamma ((k + 1 : ℕ) : ℝ))⁻¹).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
  simp only [smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Real.rpow_natCast, neg_mul]
  field_simp [hc0]

/-- Exact Laplace transform of `srSqPDF p` on `(0, ∞)` for any `s > -β_{SR}`:
`∫_{0}^{∞} e^{-s x} f_{|H_{SR}|²}(x) dx = m^m (1 + 2σ² s)^{m - 1} / (m + (2σ² m + Ω) s)^m`. -/
theorem srSqPDF_laplaceTransform (p : SRChannelParams) {s : ℝ} (hs : -srBeta p < s) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * srSqPDF p x =
      ((p.m : ℝ) ^ p.m * (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1)) /
        ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m := by
  have hr : 0 < srBeta p + s := by linarith
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * srSqPDF p x =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range p.m, srAlpha p k * (x ^ k * Real.exp (-(srBeta p + s) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [srSqPDF, ite_eq_left hx.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (-s * x) * Real.exp (-srBeta p * x) = Real.exp (-(srBeta p + s) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-s * x) * (srAlpha p k * x ^ k * Real.exp (-srBeta p * x))
        = srAlpha p k * (x ^ k * (Real.exp (-s * x) * Real.exp (-srBeta p * x))) := by ring
      _ = srAlpha p k * (x ^ k * Real.exp (-(srBeta p + s) * x)) := by rw [hexp]
  rw [hcongr, integral_finset_sum' _ _ fun k _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi k hr).const_mul (srAlpha p k)]
  have hterm : ∑ k ∈ Finset.range p.m,
      ∫ x in Set.Ioi (0 : ℝ), srAlpha p k * (x ^ k * Real.exp (-(srBeta p + s) * x)) =
      ∑ k ∈ Finset.range p.m,
        ((p.m : ℝ) ^ p.m * (Nat.choose (p.m - 1) k : ℝ) * p.Ω ^ k) /
          ((2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) *
            (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (srBeta p + s) ^ (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi k hr,
      srAlpha_eq_choose p (Finset.mem_range.mp hk)]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hden : 2 * p.σ ^ 2 * p.m + p.Ω ≠ 0 := p.denom_pos.ne'
    have hσ2 : (2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) ≠ 0 :=
      (zpow_pos p.two_sq_σ_pos _).ne'
    have hr0 : (srBeta p + s) ^ (k + 1) ≠ 0 := (pow_pos hr _).ne'
    field_simp
  rw [hterm]
  have hDs : (2 * p.σ ^ 2 * p.m + p.Ω) * (srBeta p + s) =
      (p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s := by
    rw [srBeta_eq, mul_add, mul_div_cancel₀ _ p.denom_pos.ne']
  have hden_s : 0 < (p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s := by
    rw [← hDs]
    exact mul_pos p.denom_pos hr
  have hbin : (∑ k ∈ Finset.range p.m,
      ((p.m : ℝ) ^ p.m * (Nat.choose (p.m - 1) k : ℝ) * p.Ω ^ k) /
        ((2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) *
          (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (srBeta p + s) ^ (k + 1))) =
      ((p.m : ℝ) ^ p.m /
        (((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m *
          (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1))) *
        ∑ k ∈ Finset.range p.m,
          (Nat.choose (p.m - 1) k : ℝ) * p.Ω ^ k *
            (2 * p.σ ^ 2 * ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s)) ^ (p.m - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < p.m := Finset.mem_range.mp hk
    have hsub_add : p.m - 1 - k + (k + 1) = p.m := by omega
    have hkm_add : (p.m - 1) + (k + 1) = k + p.m := by omega
    have hzpow : (2 * p.σ ^ 2) ^ ((k : ℤ) - (p.m : ℤ) + 1) =
        ((2 * p.σ ^ 2) ^ (p.m - 1 - k))⁻¹ := by
      have h1 : (k : ℤ) - (p.m : ℤ) + 1 = -(((p.m - 1 - k : ℕ) : ℤ)) := by
        have hle : k ≤ p.m - 1 := Nat.le_sub_one_of_lt hk_lt
        rw [Nat.cast_sub hle, Nat.cast_sub p.hm, Nat.cast_one]
        ring
      rw [h1, zpow_neg, zpow_natCast]
    have hden_split : (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (srBeta p + s) ^ (k + 1) =
        (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) *
          ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ (k + 1) := by
      calc
        (2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m) * (srBeta p + s) ^ (k + 1)
          = (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) *
              ((2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + 1) * (srBeta p + s) ^ (k + 1)) := by
            rw [← hkm_add, pow_add]; ring
        _ = (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) *
              ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ (k + 1) := by
            rw [← mul_pow, hDs]
    have hpow_m : ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m =
        ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ (p.m - 1 - k) *
          ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ (k + 1) := by
      rw [← pow_add, hsub_add]
    have h1 : (2 * p.σ ^ 2) ^ (p.m - 1 - k) ≠ 0 := (pow_pos (by positivity [p.hσ]) _).ne'
    have h2 : (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) ≠ 0 := (pow_pos p.denom_pos _).ne'
    have h5 : ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ (k + 1) ≠ 0 :=
      (pow_pos hden_s _).ne'
    rw [hzpow, mul_assoc _ ((2 * p.σ ^ 2 * p.m + p.Ω) ^ (k + p.m)), hden_split, hpow_m]
    field_simp [h1, h2, h5]
    rw [mul_assoc _ ((2 * p.σ ^ 2) ^ (p.m - 1 - k)), ← mul_pow]
  rw [hbin]
  have hbinom := add_pow p.Ω
    (2 * p.σ ^ 2 * ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s)) (p.m - 1)
  have hsum_binom : ∑ k ∈ Finset.range p.m,
      (Nat.choose (p.m - 1) k : ℝ) * p.Ω ^ k *
        (2 * p.σ ^ 2 * ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s)) ^ (p.m - 1 - k) =
      (p.Ω + 2 * p.σ ^ 2 * ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s)) ^ (p.m - 1) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel p.hm]
    rw [hbinom]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_binom]
  have hfac_id : p.Ω + 2 * p.σ ^ 2 * ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) =
      (2 * p.σ ^ 2 * p.m + p.Ω) * (1 + 2 * p.σ ^ 2 * s) := by ring
  rw [hfac_id, mul_pow]
  have hden0 : (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) ≠ 0 := (pow_pos p.denom_pos _).ne'
  calc
    (p.m : ℝ) ^ p.m /
        (((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m *
          (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1)) *
        ((2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) * (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1))
      = (p.m : ℝ) ^ p.m * (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1) /
          ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m *
          ((2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1) /
            (2 * p.σ ^ 2 * p.m + p.Ω) ^ (p.m - 1)) := by
        ring
    _ = (p.m : ℝ) ^ p.m * (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1) /
          ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m := by
        rw [div_self hden0, mul_one]

/-- The Shadowed-Rician squared-amplitude density `srSqPDF p` integrates to `1` on `(0, ∞)`. -/
theorem integral_srSqPDF_eq_one (p : SRChannelParams) :
    ∫ x in Set.Ioi (0 : ℝ), srSqPDF p x = 1 := by
  have h := srSqPDF_laplaceTransform p (s := 0) (by linarith [srBeta_pos p])
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, add_zero, one_pow] at h
  have hm0 : (p.m : ℝ) ^ p.m ≠ 0 := (pow_pos p.m_pos _).ne'
  rw [h, mul_one, div_self hm0]

/-- Integrability of `srSqPDF p` on `(0, ∞)`. -/
theorem integrableOn_srSqPDF_Ioi (p : SRChannelParams) :
    IntegrableOn (srSqPDF p) (Set.Ioi 0) volume := by
  refine (integrableOn_finset_sum' (Finset.range p.m)
    (fun k x ↦ srAlpha p k * (x ^ k * Real.exp (-srBeta p * x))) fun k _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi k (srBeta_pos p)).const_mul (srAlpha p k)).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
  simp only [srSqPDF, ite_eq_left hx.le]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Global Lebesgue integrability of `srSqPDF p` on `ℝ`. -/
theorem integrable_srSqPDF (p : SRChannelParams) : Integrable (srSqPDF p) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, integrableOn_srSqPDF_Ioi p⟩
  have hae : (srSqPDF p) =ᵐ[volume.restrict (Set.Iic 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
    exact srSqPDF_of_neg p (lt_of_le_of_ne hx hne)
  exact (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun_ae hae.symm

/-- Global Lebesgue integral of `srSqPDF p` over `ℝ` equals `1`. -/
theorem integral_univ_srSqPDF_eq_one (p : SRChannelParams) :
    ∫ x, srSqPDF p x = 1 := by
  have hint := integrable_srSqPDF p
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hzero : ∫ x in Set.Iic (0 : ℝ), srSqPDF p x = 0 := by
    have hae : (srSqPDF p) =ᵐ[volume.restrict (Set.Iic 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
      exact srSqPDF_of_neg p (lt_of_le_of_ne hx hne)
    rw [integral_congr_ae hae, integral_zero]
  rw [hzero, zero_add, integral_srSqPDF_eq_one]

/-- First moment of the Shadowed-Rician squared channel gain:
`∫_0^∞ x f_{|H_{SR}|²}(x) dx = Ω + 2σ²`. When normalized to unit average power, `Ω + 2σ² = 1`. -/
theorem integral_mul_srSqPDF_eq (p : SRChannelParams) :
    ∫ x in Set.Ioi (0 : ℝ), x * srSqPDF p x = p.Ω + 2 * p.σ ^ 2 := by
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x * srSqPDF p x =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range p.m, srAlpha p k * (x ^ (k + 1) * Real.exp (-srBeta p * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [srSqPDF, ite_eq_left hx.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hcongr, integral_finset_sum' _ _ fun k _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (k + 1) (srBeta_pos p)).const_mul (srAlpha p k)]
  rcases p with ⟨m, Ω, σ, hm, hΩ, hσ⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  dsimp only at *
  have hterm : ∑ k ∈ Finset.range (m' + 1),
      ∫ x in Set.Ioi (0 : ℝ),
        srAlpha ⟨m' + 1, Ω, σ, hm, hΩ, hσ⟩ k *
          (x ^ (k + 1) * Real.exp (-srBeta ⟨m' + 1, Ω, σ, hm, hΩ, hσ⟩ * x)) =
      ∑ k ∈ Finset.range (m' + 1),
        ((2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ 2 *
          ((k + 1 : ℝ) * ((Nat.choose m' k : ℝ) *
            Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k)))) /
          (((m' + 1 : ℕ) : ℝ) * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ (m' + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m' + 1 := Finset.mem_range.mp hk
    rw [integral_const_mul,
      integral_pow_mul_exp_neg_Ioi (k + 1) (srBeta_pos ⟨m' + 1, Ω, σ, hm, hΩ, hσ⟩),
      srAlpha_eq_choose ⟨m' + 1, Ω, σ, hm, hΩ, hσ⟩ hk_lt, srBeta_eq]
    dsimp only
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hσ2 : 2 * σ ^ 2 ≠ 0 := by positivity
    have hden : 2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω ≠ 0 := by positivity
    have hm0 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hzpow : (2 * σ ^ 2) ^ ((k : ℤ) - ((m' + 1 : ℕ) : ℤ) + 1) =
        1 / (2 * σ ^ 2) ^ (m' - k) := by
      have h1 : (k : ℤ) - ((m' + 1 : ℕ) : ℤ) + 1 = -(((m' - k : ℕ) : ℤ)) := by
        have hle : k ≤ m' := Nat.lt_succ_iff.mp hk_lt
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h1, zpow_neg, zpow_natCast, one_div]
    have hm_pow : ((m' + 1 : ℕ) : ℝ) ^ (m' + 1) =
        ((m' + 1 : ℕ) : ℝ) ^ (m' - k) * ((m' + 1 : ℕ) : ℝ) ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hm_pow2 : ((m' + 1 : ℕ) : ℝ) ^ (k + 2) =
        ((m' + 1 : ℕ) : ℝ) ^ (k + 1) * ((m' + 1 : ℕ) : ℝ) := pow_succ _ _
    have hden_pow1 : (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ (k + (m' + 1)) =
        (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ (m' + 1) *
          (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ k := by
      rw [pow_add, pow_add]
      ring
    have hden_pow2 : (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ (k + 2) =
        (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ k *
          (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω) ^ 2 := pow_add _ _ 2
    rw [hzpow, Nat.factorial_succ, div_pow, mul_pow _ _ (m' - k), mul_pow _ _ (m' - k),
      hm_pow, hm_pow2, hden_pow1, hden_pow2]
    push_cast
    field_simp
    ring
  rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  have hsplit : ∑ k ∈ Finset.range (m' + 1),
      ((k + 1 : ℝ) * ((Nat.choose m' k : ℝ) *
        Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k))) =
      (∑ k ∈ Finset.range (m' + 1),
        (k : ℝ) * (Nat.choose m' k : ℝ) *
          Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k)) +
      (∑ k ∈ Finset.range (m' + 1),
        (Nat.choose m' k : ℝ) *
          Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum2 : ∑ k ∈ Finset.range (m' + 1),
      (Nat.choose m' k : ℝ) *
        Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k) =
      (Ω + 2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ m' := by
    rw [add_pow Ω (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) m']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum1 : ∑ k ∈ Finset.range (m' + 1),
      (k : ℝ) * (Nat.choose m' k : ℝ) *
        Ω ^ k * (2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - k) =
      (m' : ℝ) * Ω * (Ω + 2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ)) ^ (m' - 1) := by
    cases m' with
    | zero => simp
    | succ m'' =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [add_pow Ω (2 * σ ^ 2 * (((m'' + 1 : ℕ) + 1 : ℕ) : ℝ)) m'', Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch_nat : (k + 1) * Nat.choose (m'' + 1) (k + 1) =
          (m'' + 1) * Nat.choose m'' k := by
        rw [Nat.choose_succ_succ m'' k, mul_add, mul_comm (k + 1) (m''.choose (k + 1)),
          Nat.choose_succ_right_eq m'' k]
        by_cases hk_le : k ≤ m''
        · zify [hk_le]; ring
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp hk_le)]
          ring
      have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m'' + 1) (k + 1) : ℝ) =
          ((m'' + 1 : ℕ) : ℝ) * (Nat.choose m'' k : ℝ) := by
        exact_mod_cast hch_nat
      have hsub_eq : m'' + 1 - (k + 1) = m'' - k := by omega
      rw [hsub_eq, hch, pow_succ]
      ring
  rw [hsplit, hsum1, hsum2]
  have hden : 2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω ≠ 0 := by positivity
  have hden' : Ω + 2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) =
      2 * σ ^ 2 * ((m' + 1 : ℕ) : ℝ) + Ω := add_comm _ _
  rw [hden']
  cases m' with
  | zero =>
    simp
    field_simp
    ring
  | succ m'' =>
    have hpow_ne : (2 * σ ^ 2 * (((m'' + 1 : ℕ) + 1 : ℕ) : ℝ) + Ω) ^ m'' ≠ 0 := by positivity
    have hm_ne : (((m'' + 1 : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_succ _ m'', pow_succ _ (m'' + 1), pow_succ _ m'']
    field_simp
    push_cast
    ring

/-- Borel probability measure on `ℝ` with Shadowed-Rician squared-gain density `srSqPDF p`. -/
def srSqMeasure (p : SRChannelParams) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (srSqPDF p x)

/-- `srSqMeasure p` is a probability measure. -/
instance isProbabilityMeasure_srSqMeasure (p : SRChannelParams) :
    IsProbabilityMeasure (srSqMeasure p) := by
  refine ⟨?_⟩
  rw [srSqMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_srSqPDF p)
      (Filter.Eventually.of_forall (srSqPDF_nonneg p)),
    integral_univ_srSqPDF_eq_one, ENNReal.ofReal_one]

/-- Shadowed-Rician channel amplitude PDF `f_{|H|}(x) = 2x f_{|H_{SR}|²}(x²)` for `x > 0`,
and `0` for `x ≤ 0` (Eq. (15) of `arXiv:2212.06712v1`). -/
def srAmpPDF (p : SRChannelParams) (x : ℝ) : ℝ :=
  if 0 < x then 2 * x * srSqPDF p (x ^ 2) else 0

/-- Definitional unfolding of `srAmpPDF`. -/
theorem srAmpPDF_def (p : SRChannelParams) (x : ℝ) :
    srAmpPDF p x = if 0 < x then 2 * x * srSqPDF p (x ^ 2) else 0 :=
  rfl

/-- Nonnegativity of `srAmpPDF p x`. -/
theorem srAmpPDF_nonneg (p : SRChannelParams) (x : ℝ) : 0 ≤ srAmpPDF p x := by
  by_cases hx : 0 < x
  · simp only [srAmpPDF, hx, ↓reduceIte]
    exact mul_nonneg (mul_nonneg zero_le_two hx.le) (srSqPDF_nonneg p (x ^ 2))
  · simp [srAmpPDF, hx]

/-- Strict positivity of `srAmpPDF p x` for `x > 0`. -/
theorem srAmpPDF_pos_of_pos (p : SRChannelParams) {x : ℝ} (hx : 0 < x) :
    0 < srAmpPDF p x := by
  simp only [srAmpPDF, hx, ↓reduceIte]
  exact mul_pos (mul_pos two_pos hx) (srSqPDF_pos_of_pos p (sq_pos_of_pos hx))

/-- `srAmpPDF p` vanishes for `x ≤ 0`. -/
@[simp]
theorem srAmpPDF_of_nonpos (p : SRChannelParams) {x : ℝ} (hx : x ≤ 0) :
    srAmpPDF p x = 0 := by
  simp [srAmpPDF, not_lt.mpr hx]

/-- Measurability of `srAmpPDF p`. -/
theorem measurable_srAmpPDF (p : SRChannelParams) : Measurable (srAmpPDF p) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_const.mul measurable_id).mul
    ((measurable_srSqPDF p).comp (measurable_id.pow_const 2))

/-- Borel probability measure on `ℝ` with Shadowed-Rician amplitude density `srAmpPDF p`. -/
def srAmpMeasure (p : SRChannelParams) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (srAmpPDF p x)

/-- Definitional unfolding of `srAmpMeasure`. -/
theorem srAmpMeasure_def (p : SRChannelParams) :
    srAmpMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (srAmpPDF p x) :=
  rfl

/-- Pushforward of `srSqMeasure p` under `Real.sqrt` equals `srAmpMeasure p`, deriving Eq. (15)
`f_{|H|}(x) = 2x f_{|H_{SR}|²}(x²)` from Eq. (4). -/
theorem map_sqrt_srSqMeasure (p : SRChannelParams) :
    (srSqMeasure p).map Real.sqrt = srAmpMeasure p := by
  have hint_sr : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (srSqPDF p) volume 0 (x ^ 2) :=
    fun _ _ ↦ (integrable_srSqPDF p).intervalIntegrable
  have hint_amp : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (srAmpPDF p) volume 0 x := by
    intro x hx
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * t * srSqPDF p (t ^ 2)) (Set.Icc 0 x) := by
      refine (continuous_const.mul continuous_id).continuousOn.mul ?_
      exact (continuousOn_srSqPDF_Ici p).comp (continuous_pow 2).continuousOn
        (fun t _ ↦ sq_nonneg t)
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ (ite_eq_left ht.1).symm) measurableSet_Ioc
  have hsub : ∀ x : ℝ, 0 ≤ x →
      ∫ t in (0 : ℝ)..x, srAmpPDF p t = ∫ u in (0 : ℝ)..x ^ 2, srSqPDF p u := by
    intro x hx
    have h1 : ∫ t in (0 : ℝ)..x, srAmpPDF p t =
        ∫ t in (0 : ℝ)..x, srSqPDF p (t ^ 2) * (2 * t) := by
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [srAmpPDF, ite_eq_left ht.1, mul_comm]
    have h2 : (∫ t in (0 : ℝ)..x, srSqPDF p (t ^ 2) * (2 * t)) =
        ∫ u in (0 : ℝ) ^ 2..x ^ 2, srSqPDF p u := by
      refine intervalIntegral.integral_comp_mul_deriv' (f := fun t : ℝ ↦ t ^ 2)
        (f' := fun t : ℝ ↦ 2 * t) (g := srSqPDF p) ?_ ?_ ?_
      · intro t _
        simpa using hasDerivAt_pow 2 t
      · exact (continuous_const.mul continuous_id).continuousOn
      · refine (continuousOn_srSqPDF_Ici p).mono ?_
        rintro u ⟨t, _, rfl⟩
        exact sq_nonneg t
    rw [h1, h2, zero_pow two_ne_zero]
  have heq_Iic : ∀ x : ℝ, ((srSqMeasure p).map Real.sqrt) (Set.Iic x) =
      (srAmpMeasure p) (Set.Iic x) := by
    intro x
    rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic]
    rcases le_or_gt x 0 with hx | hx
    · have hpre : Real.sqrt ⁻¹' Set.Iic x ⊆ Set.Iic 0 := by
        intro u hu
        rw [Set.mem_preimage, Set.mem_Iic] at hu
        by_contra hlt
        linarith [Real.sqrt_pos.mpr (not_le.mp hlt)]
      have hzero1 : srSqMeasure p (Set.Iic 0) = 0 := by
        rw [srSqMeasure, withDensity_apply _ measurableSet_Iic]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
          ae_restrict_mem measurableSet_Iic] with u hne hle
        simp [srSqPDF_of_neg p (lt_of_le_of_ne hle hne)]
      have hzero2 : srAmpMeasure p (Set.Iic x) = 0 := by
        rw [srAmpMeasure, withDensity_apply _ measurableSet_Iic]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        simp [srAmpPDF_of_nonpos p (ht.trans hx)]
      rw [measure_mono_null hpre hzero1, hzero2]
    · have hpre : Real.sqrt ⁻¹' Set.Iic x = Set.Iic (x ^ 2) := by
        ext u
        simp [Real.sqrt_le_iff, hx.le]
      rw [hpre, srSqMeasure, srAmpMeasure, withDensity_apply _ measurableSet_Iic,
        withDensity_apply _ measurableSet_Iic]
      have hlhs : ∫⁻ u in Set.Iic (x ^ 2), ENNReal.ofReal (srSqPDF p u) =
          ENNReal.ofReal (∫ u in (0 : ℝ)..x ^ 2, srSqPDF p u) := by
        rw [← Set.Iic_union_Ioc_eq_Iic (sq_nonneg x),
          lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl)]
        have hzero : ∫⁻ u in Set.Iic (0 : ℝ), ENNReal.ofReal (srSqPDF p u) = 0 := by
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
            ae_restrict_mem measurableSet_Iic] with u hne hle
          simp [srSqPDF_of_neg p (lt_of_le_of_ne hle hne)]
        rw [hzero, zero_add, intervalIntegral.integral_of_le (sq_nonneg x),
          ← ofReal_integral_eq_lintegral_ofReal (hint_sr x hx.le).1
            (Filter.Eventually.of_forall (srSqPDF_nonneg p))]
      have hrhs : ∫⁻ t in Set.Iic x, ENNReal.ofReal (srAmpPDF p t) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..x, srAmpPDF p t) := by
        rw [← Set.Iic_union_Ioc_eq_Iic hx.le,
          lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl)]
        have hzero : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (srAmpPDF p t) = 0 := by
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
          simp [srAmpPDF_of_nonpos p ht]
        rw [hzero, zero_add, intervalIntegral.integral_of_le hx.le,
          ← ofReal_integral_eq_lintegral_ofReal (hint_amp x hx.le).1
            (Filter.Eventually.of_forall (srAmpPDF_nonneg p))]
      rw [hlhs, hrhs, hsub x hx.le]
  have huniv : srAmpMeasure p Set.univ = 1 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (srAmpMeasure p) (Set.Iic (n : ℝ)))
        Filter.atTop (nhds (srAmpMeasure p (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop fun n m hnm ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hnm)
    have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ :=
      Set.iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge x
    rw [hunion] at htend
    have hlim2 : Filter.Tendsto (fun n : ℕ ↦ ((srSqMeasure p).map Real.sqrt) (Set.Iic (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h' : Filter.Tendsto (fun n : ℕ ↦ ((srSqMeasure p).map Real.sqrt) (Set.Iic (n : ℝ)))
          Filter.atTop (nhds (((srSqMeasure p).map Real.sqrt) (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
        tendsto_measure_iUnion_atTop fun n m hnm ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hnm)
      rw [hunion, measure_univ] at h'
      exact h'
    simp_rw [heq_Iic] at hlim2
    exact tendsto_nhds_unique htend hlim2
  have _ : IsProbabilityMeasure (srAmpMeasure p) := ⟨huniv⟩
  exact Measure.ext_of_Iic _ _ heq_Iic

instance isProbabilityMeasure_srAmpMeasure (p : SRChannelParams) :
    IsProbabilityMeasure (srAmpMeasure p) := by
  refine ⟨?_⟩
  rw [← map_sqrt_srSqMeasure,
    Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Global Lebesgue integrability of `srAmpPDF p`. -/
theorem integrable_srAmpPDF (p : SRChannelParams) : Integrable (srAmpPDF p) volume := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (srAmpMeasure p) := integrable_const 1
  rw [srAmpMeasure, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_srAmpPDF p).aemeasurable (ae_of_all _ (srAmpPDF_nonneg p))] at h1
  simpa using h1

/-- Global Lebesgue integral of `srAmpPDF p` equals `1`. -/
theorem integral_univ_srAmpPDF_eq_one (p : SRChannelParams) :
    ∫ x, srAmpPDF p x = 1 := by
  have h1 : ENNReal.ofReal (∫ x, srAmpPDF p x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_srAmpPDF p)
      (Filter.Eventually.of_forall (srAmpPDF_nonneg p)), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    change srAmpMeasure p Set.univ = 1
    exact measure_univ
  exact ENNReal.ofReal_eq_one.mp h1

/-! ### Canonical SR Baseband Channel and Distributional Laws (Eqs. (2)–(4), (15)) -/

/-- Canonical 4-coordinate sample space `Fin 4 → ℝ` for a single Shadowed-Rician link
`h_{SR} = ζ √Ω e^{jφ} + X + jY` (Eq. (2)):
- coordinate `0`: unit-power Nakagami-`m` envelope `ζ ~ Nakagami(m, 1)`,
- coordinate `1`: uniform phase `φ ~ Uniform(0, 2π]`,
- coordinates `2, 3`: independent standard normal diffuse components `Z₁, Z₂ ~ N(0, 1)` scaled
  by `σ`. -/
abbrev SRSample := Fin 4 → ℝ

/-- Coordinate probability measures for `SRSample`. -/
def srCoordMeasure (p : SRChannelParams) : Fin 4 → Measure ℝ
  | ⟨0, _⟩ => TauCeti.Probability.nakagamiMeasure p.m 1
  | ⟨1, _⟩ => TauCeti.Probability.uniformMeasure 0 (2 * π)
  | ⟨2, _⟩ => ProbabilityTheory.gaussianReal 0 1
  | ⟨3, _⟩ => ProbabilityTheory.gaussianReal 0 1

instance isProbabilityMeasure_srCoordMeasure (p : SRChannelParams) (i : Fin 4) :
    IsProbabilityMeasure (srCoordMeasure p i) := by
  fin_cases i
  · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure p.m_pos zero_lt_one
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  · change IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1)
    infer_instance
  · change IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1)
    infer_instance

/-- Joint product probability measure on `SRSample`. -/
def srSampleMeasure (p : SRChannelParams) : Measure SRSample :=
  Measure.pi (srCoordMeasure p)

instance isProbabilityMeasure_srSampleMeasure (p : SRChannelParams) :
    IsProbabilityMeasure (srSampleMeasure p) := by
  unfold srSampleMeasure
  infer_instance

/-- Complex baseband Shadowed-Rician channel sample `h_{SR} = ζ √Ω e^{jφ} + X + jY`
(Eq. (2) of `arXiv:2212.06712v1`). -/
def srBasebandChannel (p : SRChannelParams) (ω : SRSample) : ℂ :=
  (ω 0 : ℂ) * √p.Ω * Complex.exp (Complex.I * ω 1) +
    ((p.σ * ω 2 : ℝ) + Complex.I * (p.σ * ω 3 : ℝ))

/-- Pointwise evaluation of `srBasebandChannel`. -/
theorem srBasebandChannel_apply (p : SRChannelParams) (ω : SRSample) :
    srBasebandChannel p ω =
      (ω 0 : ℂ) * √p.Ω * Complex.exp (Complex.I * ω 1) +
        ((p.σ * ω 2 : ℝ) + Complex.I * (p.σ * ω 3 : ℝ)) :=
  rfl

/-- Function-level unfolding equation for `srBasebandChannel`. -/
theorem srBasebandChannel_def (p : SRChannelParams) :
    srBasebandChannel p = fun ω : SRSample ↦
      (ω 0 : ℂ) * √p.Ω * Complex.exp (Complex.I * ω 1) +
        ((p.σ * ω 2 : ℝ) + Complex.I * (p.σ * ω 3 : ℝ)) :=
  rfl

private lemma measurable_srBasebandChannel (p : SRChannelParams) :
    Measurable (srBasebandChannel p) := by
  unfold srBasebandChannel
  have h0 : Measurable fun ω : SRSample ↦ ω 0 := (continuous_apply 0).measurable
  have h1 : Measurable fun ω : SRSample ↦ ω 1 := (continuous_apply 1).measurable
  have h2 : Measurable fun ω : SRSample ↦ ω 2 := (continuous_apply 2).measurable
  have h3 : Measurable fun ω : SRSample ↦ ω 3 := (continuous_apply 3).measurable
  refine Measurable.add ?_ ?_
  · refine ((Complex.continuous_ofReal.measurable.comp h0).mul measurable_const).mul ?_
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))
  · refine (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h2)).add ?_
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h3))

private lemma normSq_srBasebandChannel (p : SRChannelParams) (ω : SRSample) :
    ‖srBasebandChannel p ω‖ ^ 2 =
      (ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2) ^ 2 +
        (ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, srBasebandChannel]
  have h1 : ((ω 0 : ℂ) * √p.Ω) = (((ω 0 * √p.Ω : ℝ) : ℂ)) := by push_cast; rfl
  have hre : ((ω 0 : ℂ) * √p.Ω * Complex.exp (Complex.I * ω 1) +
      ((p.σ * ω 2 : ℝ) + Complex.I * (p.σ * ω 3 : ℝ))).re =
      ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2 := by
    rw [h1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hexp : (Complex.exp (Complex.I * ω 1)).re = Real.cos (ω 1) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    simp [hexp]
  have him : ((ω 0 : ℂ) * √p.Ω * Complex.exp (Complex.I * ω 1) +
      ((p.σ * ω 2 : ℝ) + Complex.I * (p.σ * ω 3 : ℝ))).im =
      ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3 := by
    rw [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hexp : (Complex.exp (Complex.I * ω 1)).im = Real.sin (ω 1) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    simp [hexp]
  rw [Complex.normSq_apply, hre, him, sq, sq]

private lemma integral_exp_neg_mul_add_gaussian {s : ℝ} (hs : 0 ≤ s) (σ a : ℝ) (hσ : 0 < σ) :
    ∫ z : ℝ, Real.exp (-s * (a + σ * z) ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (1 + 2 * s * σ ^ 2) ^ (-1 / 2 : ℝ) * Real.exp (-s * a ^ 2 / (1 + 2 * s * σ ^ 2)) := by
  have hrew : ∀ z : ℝ, Real.exp (-s * (a + σ * z) ^ 2) =
      Real.exp ((-s * σ ^ 2) * (z + a / σ) ^ 2) := fun z ↦ by
    congr 1
    field_simp [hσ.ne']
    ring
  simp_rw [hrew]
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ z + a / σ) =
      ProbabilityTheory.gaussianReal (a / σ) 1 := by
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) (a / σ)
  have hint_map :
      (∫ z : ℝ, Real.exp ((-s * σ ^ 2) * (z + a / σ) ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      ∫ u : ℝ, Real.exp ((-s * σ ^ 2) * u ^ 2) ∂(ProbabilityTheory.gaussianReal (a / σ) 1) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [hint_map]
  have ht : -s * σ ^ 2 < 2⁻¹ := by nlinarith [sq_nonneg σ]
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (a / σ) ht
  simp only [ProbabilityTheory.mgf] at hmgf
  rw [hmgf]
  have hpos : 0 < 1 + 2 * s * σ ^ 2 := by positivity
  have h1 : 1 - 2 * (-s * σ ^ 2) = 1 + 2 * s * σ ^ 2 := by ring
  rw [h1]
  congr 1
  congr 1
  field_simp [hσ.ne', hpos.ne']

private lemma integral_pi_peel_zero {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (g : (Fin (n + 1) → ℝ) → ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) :
    ∫ x, g x ∂(Measure.pi μ) =
      ∫ x₀, (∫ x', g (@Fin.insertNth n (fun _ ↦ ℝ) 0 x₀ x') ∂(Measure.pi fun i : Fin n ↦ μ i.succ))
        ∂(μ 0) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ))
      (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← hmp.integral_comp']
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (e p))
      ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
    refine Integrable.of_bound (hg_meas.comp e.measurable).aestronglyMeasurable 1 ?_
    filter_upwards with p
    exact hg_bdd (e p)
  exact integral_prod _ hint

private lemma integral_exp_neg_sr_inner (p : SRChannelParams) {s : ℝ} (hs : 0 ≤ s) (ζ φ : ℝ) :
    ∫ ω23 : Fin 2 → ℝ,
      Real.exp (-s * (ζ * √p.Ω * Real.cos φ + p.σ * ω23 0) ^ 2) *
        Real.exp (-s * (ζ * √p.Ω * Real.sin φ + p.σ * ω23 1) ^ 2)
      ∂(Measure.pi fun i : Fin 2 ↦ srCoordMeasure p (i.succ.succ)) =
      (1 + 2 * p.σ ^ 2 * s)⁻¹ *
        Real.exp (-(p.Ω * s / (1 + 2 * p.σ ^ 2 * s)) * ζ ^ 2) := by
  let f : (i : Fin 2) → ℝ → ℝ
    | ⟨0, _⟩ => fun z ↦ Real.exp (-s * (ζ * √p.Ω * Real.cos φ + p.σ * z) ^ 2)
    | ⟨1, _⟩ => fun z ↦ Real.exp (-s * (ζ * √p.Ω * Real.sin φ + p.σ * z) ^ 2)
  have hprod : (fun ω23 : Fin 2 → ℝ ↦
      Real.exp (-s * (ζ * √p.Ω * Real.cos φ + p.σ * ω23 0) ^ 2) *
        Real.exp (-s * (ζ * √p.Ω * Real.sin φ + p.σ * ω23 1) ^ 2)) =
      fun ω23 : Fin 2 → ℝ ↦ ∏ i : Fin 2, f i (ω23 i) := by
    ext ω23
    rw [Fin.prod_univ_two]
  rw [hprod, integral_fin_nat_prod_eq_prod, Fin.prod_univ_two]
  have hμ0 : srCoordMeasure p ((0 : Fin 2).succ.succ) = ProbabilityTheory.gaussianReal 0 1 := rfl
  have hμ1 : srCoordMeasure p ((1 : Fin 2).succ.succ) = ProbabilityTheory.gaussianReal 0 1 := rfl
  dsimp only [f]
  rw [hμ0, hμ1, integral_exp_neg_mul_add_gaussian hs p.σ (ζ * √p.Ω * Real.cos φ) p.hσ,
    integral_exp_neg_mul_add_gaussian hs p.σ (ζ * √p.Ω * Real.sin φ) p.hσ]
  have hpos : 0 < 1 + 2 * p.σ ^ 2 * s := by positivity
  have hrpow : (1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ) * (1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ) =
      (1 + 2 * p.σ ^ 2 * s)⁻¹ := by
    rw [← Real.rpow_add (by linarith), show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, show 1 + 2 * s * p.σ ^ 2 = 1 + 2 * p.σ ^ 2 * s by ring]
  have hexp :
      Real.exp (-s * (ζ * √p.Ω * Real.cos φ) ^ 2 / (1 + 2 * s * p.σ ^ 2)) *
        Real.exp (-s * (ζ * √p.Ω * Real.sin φ) ^ 2 / (1 + 2 * s * p.σ ^ 2)) =
      Real.exp (-(p.Ω * s / (1 + 2 * p.σ ^ 2 * s)) * ζ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have htrig : (ζ * √p.Ω * Real.cos φ) ^ 2 + (ζ * √p.Ω * Real.sin φ) ^ 2 =
        ζ ^ 2 * p.Ω * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt p.hΩ.le]
      ring
    rw [← add_div, ← mul_add, htrig, Real.cos_sq_add_sin_sq, mul_one]
    ring
  calc
    (1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-s * (ζ * √p.Ω * Real.cos φ) ^ 2 / (1 + 2 * s * p.σ ^ 2)) *
        ((1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-s * (ζ * √p.Ω * Real.sin φ) ^ 2 / (1 + 2 * s * p.σ ^ 2)))
      = ((1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ) * (1 + 2 * s * p.σ ^ 2) ^ (-1 / 2 : ℝ)) *
          (Real.exp (-s * (ζ * √p.Ω * Real.cos φ) ^ 2 / (1 + 2 * s * p.σ ^ 2)) *
            Real.exp (-s * (ζ * √p.Ω * Real.sin φ) ^ 2 / (1 + 2 * s * p.σ ^ 2))) := by ring
    _ = (1 + 2 * p.σ ^ 2 * s)⁻¹ *
          Real.exp (-(p.Ω * s / (1 + 2 * p.σ ^ 2 * s)) * ζ ^ 2) := by rw [hrpow, hexp]

private lemma srSqMeasure_laplaceTransform (p : SRChannelParams) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂(srSqMeasure p) =
      ((p.m : ℝ) ^ p.m * (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1)) /
        ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) ^ p.m := by
  have hint_glob : Integrable (fun x : ℝ ↦ Real.exp (-s * x) * srSqPDF p x) volume := by
    have hbdd : ∀ x : ℝ, ‖Real.exp (-s * x) * srSqPDF p x‖ ≤ srSqPDF p x := by
      intro x
      by_cases hx : 0 ≤ x
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (srSqPDF_nonneg p x))]
        exact mul_le_of_le_one_left (srSqPDF_nonneg p x)
          (Real.exp_le_one_iff.mpr (by nlinarith))
      · simp [srSqPDF, hx]
    exact (integrable_srSqPDF p).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (measurable_srSqPDF p).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbdd)
  rw [srSqMeasure, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_srSqPDF p).aemeasurable (ae_of_all _ (srSqPDF_nonneg p))]
  have hcongr : (∫ x, srSqPDF p x • Real.exp (-s * x)) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * srSqPDF p x := by
    have hmul : (fun x ↦ srSqPDF p x • Real.exp (-s * x)) =
        fun x ↦ Real.exp (-s * x) * srSqPDF p x := by
      ext x
      rw [smul_eq_mul, mul_comm]
    rw [hmul, ← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_glob.integrableOn hint_glob.integrableOn]
    have hzero : ∫ x in Set.Iic (0 : ℝ), Real.exp (-s * x) * srSqPDF p x = 0 := by
      have hae : (fun x ↦ Real.exp (-s * x) * srSqPDF p x) =ᵐ[volume.restrict (Set.Iic 0)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
        simp [srSqPDF_of_neg p (lt_of_le_of_ne hx hne)]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero, zero_add]
  rw [hcongr]
  exact srSqPDF_laplaceTransform p (by linarith [srBeta_pos p])

/-- Exact squared-magnitude law of `h_{SR} = ζ √Ω e^{jφ} + X + jY` (Eqs. (2)–(4) of
`arXiv:2212.06712v1`): under the joint product probability measure `srSampleMeasure p`,
`|h_{SR}|²` has distribution `srSqMeasure p` with PDF `srSqPDF p` (and `srSqPDFKummer p`). -/
theorem hasLaw_normSq_srBasebandChannel (p : SRChannelParams) :
    ProbabilityTheory.HasLaw (fun ω ↦ ‖srBasebandChannel p ω‖ ^ 2)
      (srSqMeasure p) (srSampleMeasure p) := by
  have hmeas_sq : Measurable (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) :=
    (measurable_srBasebandChannel p).norm.pow_const 2
  refine ⟨hmeas_sq.aemeasurable, ?_⟩
  let f : SRSample → ℝ≥0 := fun ω ↦ (‖srBasebandChannel p ω‖ ^ 2).toNNReal
  let g : ℝ → ℝ≥0 := Real.toNNReal
  have hf_meas : Measurable f := measurable_real_toNNReal.comp hmeas_sq
  have hg_meas : Measurable g := measurable_real_toNNReal
  have hpi_eq : (srSampleMeasure p).map f = (srSqMeasure p).map g := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ ?_
    rw [integral_map hf_meas.aemeasurable (by fun_prop),
      integral_map hg_meas.aemeasurable (by fun_prop)]
    have hrhs : (∫ x, Real.exp (-s * (g x : ℝ)) ∂(srSqMeasure p)) =
        ∫ x, Real.exp (-s * x) ∂(srSqMeasure p) := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ x ∂(srSqMeasure p), 0 ≤ x := by
        rw [srSqMeasure, ae_withDensity_iff (measurable_srSqPDF p).ennreal_ofReal]
        filter_upwards with x hne
        by_contra hlt
        exact hne (by simp [srSqPDF_of_neg p (not_le.mp hlt)])
      filter_upwards [hae] with x hx
      simp only [g, Real.coe_toNNReal x hx]
    rw [hrhs, srSqMeasure_laplaceTransform p hs]
    have hsplit : (∫ ω, Real.exp (-s * (f ω : ℝ)) ∂(srSampleMeasure p)) =
        ∫ ω : SRSample,
          Real.exp (-s * (ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2) ^ 2) *
            Real.exp (-s * (ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3) ^ 2)
          ∂(srSampleMeasure p) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hcoe : (f ω : ℝ) = ‖srBasebandChannel p ω‖ ^ 2 :=
        Real.coe_toNNReal _ (sq_nonneg _)
      dsimp only
      rw [hcoe, normSq_srBasebandChannel, ← Real.exp_add]
      congr 1
      ring
    have hmeas_g : Measurable (fun ω : SRSample ↦
        Real.exp (-s * (ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2) ^ 2) *
          Real.exp (-s * (ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3) ^ 2)) := by
      fun_prop
    rw [hsplit, srSampleMeasure, integral_pi_peel_zero _ _ hmeas_g]
    · have hinner_ζ : ∀ ζ : ℝ,
          (∫ x' : Fin 3 → ℝ,
            Real.exp (-s * ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 0 * √p.Ω *
              Real.cos ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 1) +
              p.σ * (@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 2) ^ 2) *
            Real.exp (-s * ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 0 * √p.Ω *
              Real.sin ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 1) +
              p.σ * (@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 3) ^ 2)
            ∂(Measure.pi fun i : Fin 3 ↦ srCoordMeasure p i.succ)) =
          (1 + 2 * p.σ ^ 2 * s)⁻¹ *
            Real.exp (-(p.Ω * s / (1 + 2 * p.σ ^ 2 * s)) * ζ ^ 2) := by
        intro ζ
        have hrew3 : (fun x' : Fin 3 → ℝ ↦
            Real.exp (-s * ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 0 * √p.Ω *
              Real.cos ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 1) +
              p.σ * (@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 2) ^ 2) *
            Real.exp (-s * ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 0 * √p.Ω *
              Real.sin ((@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 1) +
              p.σ * (@Fin.insertNth 3 (fun _ ↦ ℝ) 0 ζ x') 3) ^ 2)) =
            fun x' : Fin 3 → ℝ ↦
              Real.exp (-s * (ζ * √p.Ω * Real.cos (x' 0) + p.σ * x' 1) ^ 2) *
                Real.exp (-s * (ζ * √p.Ω * Real.sin (x' 0) + p.σ * x' 2) ^ 2) := by
          ext x'
          rfl
        have hmeas_g3 : Measurable (fun x' : Fin 3 → ℝ ↦
            Real.exp (-s * (ζ * √p.Ω * Real.cos (x' 0) + p.σ * x' 1) ^ 2) *
              Real.exp (-s * (ζ * √p.Ω * Real.sin (x' 0) + p.σ * x' 2) ^ 2)) := by
          fun_prop
        rw [hrew3, integral_pi_peel_zero _ _ hmeas_g3]
        · have hφ : ∀ φ : ℝ,
              (∫ x'' : Fin 2 → ℝ,
                Real.exp (-s * (ζ * √p.Ω * Real.cos ((@Fin.insertNth 2 (fun _ ↦ ℝ) 0 φ x'') 0) +
                  p.σ * (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 φ x'') 1) ^ 2) *
                Real.exp (-s * (ζ * √p.Ω * Real.sin ((@Fin.insertNth 2 (fun _ ↦ ℝ) 0 φ x'') 0) +
                  p.σ * (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 φ x'') 2) ^ 2)
                ∂(Measure.pi fun i : Fin 2 ↦ srCoordMeasure p i.succ.succ)) =
              (1 + 2 * p.σ ^ 2 * s)⁻¹ *
                Real.exp (-(p.Ω * s / (1 + 2 * p.σ ^ 2 * s)) * ζ ^ 2) := by
            intro φ
            exact integral_exp_neg_sr_inner p hs ζ φ
          simp_rw [hφ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
            smul_eq_mul, one_mul]
        · intro x'
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          have hc1 : Real.exp (-s * (ζ * √p.Ω * Real.cos (x' 0) + p.σ * x' 1) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (by nlinarith [sq_nonneg (ζ * √p.Ω * Real.cos (x' 0) + p.σ * x' 1)])
          have hc2 : Real.exp (-s * (ζ * √p.Ω * Real.sin (x' 0) + p.σ * x' 2) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (by nlinarith [sq_nonneg (ζ * √p.Ω * Real.sin (x' 0) + p.σ * x' 2)])
          exact (mul_le_mul hc1 hc2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
      simp_rw [hinner_ζ, integral_const_mul]
      simp only [srCoordMeasure]
      let u : ℝ := p.Ω * s / (1 + 2 * p.σ ^ 2 * s)
      have hu_nn : 0 ≤ u := by positivity [p.hΩ]
      have hmap_nak : (TauCeti.Probability.nakagamiMeasure p.m 1).map (fun x : ℝ ↦ x ^ 2) =
          ProbabilityTheory.gammaMeasure p.m p.m := by
        simpa using TauCeti.Probability.nakagamiMeasure_map_sq p.m_pos zero_lt_one
      have hint_nak :
          (∫ ζ : ℝ, Real.exp (-u * ζ ^ 2) ∂(TauCeti.Probability.nakagamiMeasure p.m 1)) =
          ∫ y : ℝ, Real.exp (-u * y) ∂(ProbabilityTheory.gammaMeasure p.m p.m) := by
        rw [← hmap_nak, integral_map (by fun_prop) (by fun_prop)]
      rw [hint_nak]
      let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.m_pos p.m_pos
      have hmgf_gam := TauCeti.Probability.mgf_id_gammaMeasure (a := (p.m : ℝ)) (r := (p.m : ℝ))
        p.m_pos p.m_pos (t := -u) (by linarith [p.m_pos])
      simp only [ProbabilityTheory.mgf, id_eq] at hmgf_gam
      rw [hmgf_gam]
      have hpos1 : 0 < 1 + 2 * p.σ ^ 2 * s := by positivity
      have hpos2 : 0 < (p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s := by positivity [p.m_pos, p.hΩ]
      have hbase_eq : 1 - -u / (p.m : ℝ) =
          ((p.m : ℝ) + (2 * p.σ ^ 2 * p.m + p.Ω) * s) / ((p.m : ℝ) * (1 + 2 * p.σ ^ 2 * s)) := by
        simp only [u]
        field_simp [p.m_pos.ne', hpos1.ne']
        ring
      rw [hbase_eq, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, mul_pow]
      have hpow_m : (1 + 2 * p.σ ^ 2 * s) ^ p.m =
          (1 + 2 * p.σ ^ 2 * s) ^ (p.m - 1) * (1 + 2 * p.σ ^ 2 * s) := by
        nth_rw 1 [← Nat.sub_add_cancel p.hm, pow_add, pow_one]
      rw [hpow_m]
      field_simp [hpos1.ne', hpos2.ne']
    · intro ω
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      have hc1 : Real.exp (-s * (ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by nlinarith [sq_nonneg (ω 0 * √p.Ω * Real.cos (ω 1) + p.σ * ω 2)])
      have hc2 : Real.exp (-s * (ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by nlinarith [sq_nonneg (ω 0 * √p.Ω * Real.sin (ω 1) + p.σ * ω 3)])
      exact (mul_le_mul hc1 hc2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  have hcomp_f : (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) =
      (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ f := by
    ext ω
    simp [f, Real.coe_toNNReal _ (sq_nonneg _)]
  have hcomp_g : id =ᵐ[srSqMeasure p] (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ g := by
    have hae : ∀ᵐ x ∂(srSqMeasure p), 0 ≤ x := by
      rw [srSqMeasure, ae_withDensity_iff (measurable_srSqPDF p).ennreal_ofReal]
      filter_upwards with x hne
      by_contra hlt
      exact hne (by simp [srSqPDF_of_neg p (not_le.mp hlt)])
    filter_upwards [hae] with x hx
    simp [g, Real.coe_toNNReal x hx]
  rw [hcomp_f, ← Measure.map_map NNReal.continuous_coe.measurable hf_meas, hpi_eq,
    Measure.map_map NNReal.continuous_coe.measurable hg_meas, ← Measure.map_congr hcomp_g,
    Measure.map_id]

/-- Exact amplitude law of `|h_{SR}|` (Eq. (15) of `arXiv:2212.06712v1`): under `srSampleMeasure p`,
`‖srBasebandChannel p ω‖` has distribution `srAmpMeasure p` with PDF `srAmpPDF p`. -/
theorem hasLaw_norm_srBasebandChannel (p : SRChannelParams) :
    ProbabilityTheory.HasLaw (fun ω ↦ ‖srBasebandChannel p ω‖)
      (srAmpMeasure p) (srSampleMeasure p) := by
  have hrew : (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖) =
      Real.sqrt ∘ (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) := by
    ext ω
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hmeas_sq : Measurable (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) :=
    (measurable_srBasebandChannel p).norm.pow_const 2
  rw [hrew, ← map_sqrt_srSqMeasure]
  exact ⟨(Real.continuous_sqrt.measurable.comp hmeas_sq).aemeasurable, by
    rw [← Measure.map_map Real.continuous_sqrt.measurable hmeas_sq,
      (hasLaw_normSq_srBasebandChannel p).map_eq]⟩

/-! ### Decode-and-Forward Decoding Threshold (Section II) -/

/-- Minimum required SNR threshold `η_{th} = 2^{R B} - 1` for decode-and-forward (DF) reception
with data rate `R` and bandwidth `B` (`arXiv:2212.06712v1`, Section II, line 89). -/
def decodingThreshold (R B : ℝ) : ℝ :=
  (2 : ℝ) ^ (R * B) - 1

/-- Strict positivity of `η_{th} = 2^{R B} - 1` whenever `0 < R` and `0 < B`. -/
theorem decodingThreshold_pos {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    0 < decodingThreshold R B := by
  rw [decodingThreshold, sub_pos]
  exact Real.one_lt_rpow one_lt_two (mul_pos hR hB)

/-- Strict monotonicity of `decodingThreshold` in data rate `R` for fixed `B > 0`. -/
theorem decodingThreshold_strictMono_rate {B : ℝ} (hB : 0 < B) :
    StrictMono fun R : ℝ ↦ decodingThreshold R B := by
  intro R₁ R₂ hR
  simp only [decodingThreshold, sub_lt_sub_iff_right]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_right hR hB)

end Papers.arxiv_2212_06712
