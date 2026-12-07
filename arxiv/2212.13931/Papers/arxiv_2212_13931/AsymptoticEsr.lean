module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.ErgodicSecrecyRate
public import Papers.arxiv_2212_13931.AsymptoticLimits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Asymptotic Ergodic Secrecy Rate Analysis

This module formalizes Section VII (`\label{section_asymptotic_ESR}`) of `arXiv:2212.13931v3`:

- High-SNR ($\lambda_{\mathrm{D}} \to 0^+$) asymptotic straight-line ESR characterizations
  $\mathcal{C}_{\mathrm{erg}} = S^\infty (\ln(1/\lambda_{\mathrm{D}}) - L^\infty) + o(1)$ for
  `MIN-ES-BKU`, `MIN-ES-BKA`, `TTS-BKU`, and `TTS-BKA`.
- High-SNR ratio CDFs for single-link, `OTS-BKU`, and `OTS-BKA`, together with the $K = 1$
  asymptotic straight-line ESR characterizations involving harmonic numbers $H_{n-1}$.
- High-SNR slope and power-offset comparison theorems across backhaul knowledge regimes and
  selection schemes, plus unconditional non-degenerate joint-hypothesis witnesses.

All results are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### High-SNR Slope, Power-Offset, and High-SNR OTS Ratio Definitions -/

/-- High-SNR ESR slope $S^\infty = s / \ln 2$ in the BKU case (Section VII). -/
def slopeBku (s : ℝ) : ℝ := s / Real.log 2

/-- Definitional unfolding lemma for `slopeBku`. -/
lemma slopeBku_def : slopeBku = fun s ↦ s / Real.log 2 := by rfl

/-- Pointwise evaluation of `slopeBku`. -/
@[simp] lemma slopeBku_apply (s : ℝ) : slopeBku s = s / Real.log 2 := by rfl

/-- High-SNR ESR slope $S^\infty = (1 - (1 - s)^N) / \ln 2$ in the BKA case (Section VII). -/
def slopeBka (N : ℕ) (s : ℝ) : ℝ := (1 - (1 - s) ^ N) / Real.log 2

/-- Definitional unfolding lemma for `slopeBka`. -/
lemma slopeBka_def : slopeBka = fun N s ↦ (1 - (1 - s) ^ N) / Real.log 2 := by rfl

/-- Pointwise evaluation of `slopeBka`. -/
@[simp] lemma slopeBka_apply (N : ℕ) (s : ℝ) : slopeBka N s = (1 - (1 - s) ^ N) / Real.log 2 := by
  rfl

/-- High-SNR ESR power offset $L^\infty$ for `MIN-ES-BKU` (`\label{l_infinity_min_without}`). -/
def offsetMinEsBku {K : ℕ} (N : ℕ) (lamE : Fin K → ℝ) : ℝ :=
  Real.eulerMascheroniConstant - ∑ i ∈ multiIndexSet K N,
    hypoMinWeight lamE i * Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i)

/-- Definitional unfolding lemma for `offsetMinEsBku`. -/
lemma offsetMinEsBku_def {K : ℕ} : offsetMinEsBku (K := K) = fun N lamE ↦
    Real.eulerMascheroniConstant - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
      Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i) := by rfl

/-- Pointwise evaluation of `offsetMinEsBku`. -/
@[simp] lemma offsetMinEsBku_apply {K : ℕ} (N : ℕ) (lamE : Fin K → ℝ) :
    offsetMinEsBku N lamE = Real.eulerMascheroniConstant - ∑ i ∈ multiIndexSet K N,
      hypoMinWeight lamE i * Real.exp (tildeLamE lamE i) *
        Real.cauchyExpIntegral (-tildeLamE lamE i) := by rfl

/-- High-SNR ESR power offset $L^\infty$ for `MIN-ES-BKA` (`\label{l_infinity_min_with}`). -/
def offsetMinEsBka {K : ℕ} (N : ℕ) (s : ℝ) (lamE : Fin K → ℝ) : ℝ :=
  (1 - (1 - s) ^ N)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
    (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i *
      (Real.eulerMascheroniConstant -
        Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i))

/-- Definitional unfolding lemma for `offsetMinEsBka`. -/
lemma offsetMinEsBka_def {K : ℕ} : offsetMinEsBka (K := K) = fun N s lamE ↦
    (1 - (1 - s) ^ N)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i *
        (Real.eulerMascheroniConstant -
          Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i)) := by rfl

/-- Pointwise evaluation of `offsetMinEsBka`. -/
@[simp] lemma offsetMinEsBka_apply {K : ℕ} (N : ℕ) (s : ℝ) (lamE : Fin K → ℝ) :
    offsetMinEsBka N s lamE = (1 - (1 - s) ^ N)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i *
          (Real.eulerMascheroniConstant -
            Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i)) := by rfl

/-- High-SNR ESR power offset $L^\infty$ for `TTS-BKU` (`\label{l_inf_tts_without}`). -/
def offsetTtsBku {K : ℕ} (N : ℕ) (lamE : Fin K → ℝ) : ℝ :=
  Real.eulerMascheroniConstant + ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
    (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
      (Real.log n - Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k))

/-- Definitional unfolding lemma for `offsetTtsBku`. -/
lemma offsetTtsBku_def {K : ℕ} : offsetTtsBku (K := K) = fun N lamE ↦
    Real.eulerMascheroniConstant + ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
        (Real.log n - Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) := by rfl

/-- Pointwise evaluation of `offsetTtsBku`. -/
@[simp] lemma offsetTtsBku_apply {K : ℕ} (N : ℕ) (lamE : Fin K → ℝ) :
    offsetTtsBku N lamE = Real.eulerMascheroniConstant +
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (Real.log n - Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) := by rfl

/-- High-SNR ESR power offset $L^\infty$ for `TTS-BKA` (`\label{l_inf_tts_with}`). -/
def offsetTtsBka {K : ℕ} (N : ℕ) (s : ℝ) (lamE : Fin K → ℝ) : ℝ :=
  (1 - (1 - s) ^ N)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
    (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
      (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
        (Real.eulerMascheroniConstant + Real.log q -
          Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k))

/-- Definitional unfolding lemma for `offsetTtsBka`. -/
lemma offsetTtsBka_def {K : ℕ} : offsetTtsBka (K := K) = fun N s lamE ↦
    (1 - (1 - s) ^ N)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
      (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
          (Real.eulerMascheroniConstant + Real.log q -
            Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) := by rfl

/-- Pointwise evaluation of `offsetTtsBka`. -/
@[simp] lemma offsetTtsBka_apply {K : ℕ} (N : ℕ) (s : ℝ) (lamE : Fin K → ℝ) :
    offsetTtsBka N s lamE = (1 - (1 - s) ^ N)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
            (Real.eulerMascheroniConstant + Real.log q -
              Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) := by rfl

/-- Real harmonic number $H_m = \sum_{j=0}^{m-1} (j + 1)^{-1}$. -/
def harmonicReal (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, ((j + 1 : ℝ))⁻¹

/-- Definitional unfolding lemma for `harmonicReal`. -/
lemma harmonicReal_def : harmonicReal = fun m ↦ ∑ j ∈ Finset.range m, ((j + 1 : ℝ))⁻¹ := by rfl

/-- Pointwise evaluation of `harmonicReal`. -/
@[simp] lemma harmonicReal_apply (m : ℕ) :
    harmonicReal m = ∑ j ∈ Finset.range m, ((j + 1 : ℝ))⁻¹ := by rfl

/-- High-SNR ESR power offset $L^\infty$ for `OTS-BKU` with $K = 1$
(`\label{l_inf_ots_without}`). -/
def offsetOtsBkuK1 (N : ℕ) (lamE1 : ℝ) : ℝ :=
  Real.log lamE1⁻¹ +
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * harmonicReal (n - 1)

/-- Definitional unfolding lemma for `offsetOtsBkuK1`. -/
lemma offsetOtsBkuK1_def : offsetOtsBkuK1 = fun N lamE1 ↦ Real.log lamE1⁻¹ +
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
      harmonicReal (n - 1) := by rfl

/-- Pointwise evaluation of `offsetOtsBkuK1`. -/
@[simp] lemma offsetOtsBkuK1_apply (N : ℕ) (lamE1 : ℝ) :
    offsetOtsBkuK1 N lamE1 = Real.log lamE1⁻¹ +
      ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * harmonicReal (n - 1) := by
  rfl

/-- High-SNR ESR power offset $L^\infty$ for `OTS-BKA` with $K = 1$ (`\label{l_inf_ots_with}`). -/
def offsetOtsBkaK1 (N : ℕ) (s lamE1 : ℝ) : ℝ :=
  Real.log lamE1⁻¹ + ∑ n ∈ Finset.Icc 1 N,
    (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n / (1 - (1 - s) ^ N) * harmonicReal (n - 1)

/-- Definitional unfolding lemma for `offsetOtsBkaK1`. -/
lemma offsetOtsBkaK1_def : offsetOtsBkaK1 = fun N s lamE1 ↦ Real.log lamE1⁻¹ +
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n /
      (1 - (1 - s) ^ N) * harmonicReal (n - 1) := by rfl

/-- Pointwise evaluation of `offsetOtsBkaK1`. -/
@[simp] lemma offsetOtsBkaK1_apply (N : ℕ) (s lamE1 : ℝ) :
    offsetOtsBkaK1 N s lamE1 = Real.log lamE1⁻¹ + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n / (1 - (1 - s) ^ N) *
        harmonicReal (n - 1) := by rfl

/-- High-SNR single-link SNR ratio $\Gamma_{\mathrm{SD}} / \Gamma_{\mathrm{SE}}$
(`\label{gamma_r_high_snr}`). -/
def highSnrRatio {Ω : Type*} (γSD γSE : Ω → ℝ) (ω : Ω) : ℝ := γSD ω / γSE ω

/-- Definitional unfolding lemma for `highSnrRatio`. -/
lemma highSnrRatio_def {Ω : Type*} (γSD γSE : Ω → ℝ) :
    highSnrRatio γSD γSE = fun ω ↦ γSD ω / γSE ω := by rfl

/-- Pointwise evaluation of `highSnrRatio`. -/
@[simp] lemma highSnrRatio_apply {Ω : Type*} (γSD γSE : Ω → ℝ) (ω : Ω) :
    highSnrRatio γSD γSE ω = γSD ω / γSE ω := by rfl

/-- High-SNR end-to-end SNR ratio for `OTS-BKU` (`\label{gamma_ots_high_snr}`). -/
def highSnrOtsBku {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  let nStar := argMaxFin fun n ↦ highSnrRatio (SD n) (SE n) ω
  if B nStar ω then highSnrRatio (SD nStar) (SE nStar) ω else 1

/-- Definitional unfolding lemma for `highSnrOtsBku`. -/
lemma highSnrOtsBku_def {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) : highSnrOtsBku B SD SE = fun ω ↦
      let nStar := argMaxFin fun n ↦ highSnrRatio (SD n) (SE n) ω
      if B nStar ω then highSnrRatio (SD nStar) (SE nStar) ω else 1 := by rfl

/-- Pointwise evaluation of `highSnrOtsBku`. -/
@[simp] lemma highSnrOtsBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : highSnrOtsBku B SD SE ω =
      let nStar := argMaxFin fun n ↦ highSnrRatio (SD n) (SE n) ω
      if B nStar ω then highSnrRatio (SD nStar) (SE nStar) ω else 1 := by rfl

/-- High-SNR end-to-end SNR ratio for `OTS-BKA` (Section VII-C). -/
def highSnrOtsBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ highSnrRatio (SD n) (SE n) ω
    highSnrRatio (SD nStar) (SE nStar) ω
  else 1

/-- Definitional unfolding lemma for `highSnrOtsBka`. -/
lemma highSnrOtsBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) : highSnrOtsBka B SD SE = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ highSnrRatio (SD n) (SE n) ω
        highSnrRatio (SD nStar) (SE nStar) ω
      else 1 := by rfl

/-- Pointwise evaluation of `highSnrOtsBka`. -/
@[simp] lemma highSnrOtsBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : highSnrOtsBka B SD SE ω =
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ highSnrRatio (SD n) (SE n) ω
        highSnrRatio (SD nStar) (SE nStar) ω
      else 1 := by rfl

/-! ### Private Combinatorial and Asymptotic Limit Helpers -/

private lemma sum_Icc_choose_neg_one_pow (N : ℕ) [NeZero N] :
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) = 1 := by
  have h := one_sub_pow_eq_sum_Icc (1 : ℝ) N
  simp only [sub_self, zero_pow (NeZero.ne N), one_pow, mul_one] at h
  linarith

private lemma sum_Icc_choose_pow_sub_mul_pow (N : ℕ) (s : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n =
      1 - (1 - s) ^ N := by
  have h := sum_Icc_choose_one_sub_pow s 0 N
  have hzero : ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
      (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (-1 : ℝ) ^ (q + 1) * (0 : ℝ) ^ q = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
      simp [zero_pow hq0]
  rw [hzero, sub_zero] at h
  simp only [one_pow, mul_one] at h
  linarith

private lemma one_sub_one_sub_pow_pos {N : ℕ} [NeZero N] {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 < 1 - (1 - s) ^ N := by
  have hpow : (1 - s) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) (NeZero.ne N)
  linarith

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (M : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ m ∈ M, Tendsto (f m) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ m ∈ M, f m x) l (𝓝 0) := by
  classical
  induction M using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
    rwa [add_zero] at hadd

private lemma tendsto_exp_mul_cauchyExpIntegral_add {b c : ℝ} (hb : 0 < b) :
    Tendsto
      (fun lamD : ℝ ↦ Real.exp (b + c * lamD) * Real.cauchyExpIntegral (-(b + c * lamD)))
      (𝓝[>] 0) (𝓝 (Real.exp b * Real.cauchyExpIntegral (-b))) := by
  have hcont_ei : ContinuousAt Real.cauchyExpIntegral (-(b + c * 0)) := by
    rw [mul_zero, add_zero]
    exact (Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hb.ne')).continuousAt
  have harg : ContinuousAt (fun lamD : ℝ ↦ -(b + c * lamD)) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).neg).continuousAt
  have hcomp : ContinuousAt (fun lamD : ℝ ↦ Real.cauchyExpIntegral (-(b + c * lamD))) 0 :=
    hcont_ei.comp (f := fun lamD : ℝ ↦ -(b + c * lamD)) harg
  have hexp : ContinuousAt (fun lamD : ℝ ↦ Real.exp (b + c * lamD)) 0 :=
    (Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id)))
      |>.continuousAt
  have hprod : Tendsto (fun lamD : ℝ ↦
      Real.exp (b + c * lamD) * Real.cauchyExpIntegral (-(b + c * lamD)))
      (𝓝 0) (𝓝 (Real.exp (b + c * 0) * Real.cauchyExpIntegral (-(b + c * 0)))) :=
    (hexp.mul hcomp).tendsto
  rw [mul_zero, add_zero] at hprod
  exact hprod.mono_left nhdsWithin_le_nhds

private lemma tendsto_diff_term {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto
      (fun lamD : ℝ ↦
        (Real.exp (b + c * lamD) * Real.cauchyExpIntegral (-(b + c * lamD)) -
          Real.exp (c * lamD) * Real.cauchyExpIntegral (-(c * lamD))) -
          (Real.log lamD⁻¹ - (Real.eulerMascheroniConstant + Real.log c -
            Real.exp b * Real.cauchyExpIntegral (-b))))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_exp_mul_cauchyExpIntegral_add (c := c) hb).sub_const
    (Real.exp b * Real.cauchyExpIntegral (-b))
  rw [sub_self] at h1
  have hsum := h1.add (tendsto_exp_mul_expIntegralE1_add_log hc)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (mul_pos hc hlamD),
    Real.log_mul hc.ne' hlamD.ne', Real.log_inv]
  ring

private lemma tendsto_weighted_diff_sum {ι : Type*} (M : Finset ι)
    (w b c : ι → ℝ) (hb : ∀ m ∈ M, 0 < b m) (hc : ∀ m ∈ M, 0 < c m) :
    Tendsto
      (fun lamD : ℝ ↦
        (∑ m ∈ M, w m *
          (Real.exp (b m + c m * lamD) * Real.cauchyExpIntegral (-(b m + c m * lamD)) -
            Real.exp (c m * lamD) * Real.cauchyExpIntegral (-(c m * lamD)))) -
        ((∑ m ∈ M, w m) * Real.log lamD⁻¹ -
          ∑ m ∈ M, w m * (Real.eulerMascheroniConstant + Real.log (c m) -
            Real.exp (b m) * Real.cauchyExpIntegral (-b m))))
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finset_sum_zero M fun m hm ↦ by
    have hm' := (tendsto_diff_term (hb m hm) (hc m hm)).const_mul (w m)
    rwa [mul_zero] at hm'
  refine h.congr fun lamD ↦ ?_
  rw [Finset.sum_mul]
  calc ∑ m ∈ M, w m *
          ((Real.exp (b m + c m * lamD) * Real.cauchyExpIntegral (-(b m + c m * lamD)) -
            Real.exp (c m * lamD) * Real.cauchyExpIntegral (-(c m * lamD))) -
            (Real.log lamD⁻¹ - (Real.eulerMascheroniConstant + Real.log (c m) -
              Real.exp (b m) * Real.cauchyExpIntegral (-b m))))
      = ∑ m ∈ M,
          (w m * (Real.exp (b m + c m * lamD) * Real.cauchyExpIntegral (-(b m + c m * lamD)) -
            Real.exp (c m * lamD) * Real.cauchyExpIntegral (-(c m * lamD))) -
            w m * Real.log lamD⁻¹ +
            w m * (Real.eulerMascheroniConstant + Real.log (c m) -
              Real.exp (b m) * Real.cauchyExpIntegral (-b m))) :=
        Finset.sum_congr rfl fun m _ ↦ by ring
    _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma bka_slope_cancel {d l A B C : ℝ} (hd : d ≠ 0) :
    (1 / l) * (B - (d * A - C)) = (1 / l) * B - (d / l) * (A - d⁻¹ * C) := by
  field_simp [hd]

/-! ### Asymptotic ESR Theorems for `MIN-ES` and `TTS` (Sections VII-A and VII-B) -/

/-- High-SNR asymptotic ESR characterization for `MIN-ES-BKU` (Section VII-A,
`\label{eq_asy_ESR_MINESMKU}` and `\label{eq_straight_line_form_ESR_MINESBKU}`). -/
theorem tendsto_esr_minEsBku_asymp {N K : ℕ} [NeZero N] [NeZero K]
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N K s lamD lamE)
          (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
            (canonicalBackhaulSE N K)) -
          slopeBku s * (Real.log lamD⁻¹ - offsetMinEsBku N lamE))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_weighted_diff_sum (multiIndexSet K N) (hypoMinWeight lamE)
    (tildeLamE lamE) (fun _ ↦ 1) (fun i hi ↦ tildeLamE_pos hlamE_pos (NeZero.pos N) hi)
    (fun _ _ ↦ zero_lt_one)).const_mul (s / Real.log 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [(esr_canonical_joint_witness N K hs0 hs1 hlamD hlamE_pos hlamE_inj).1,
    sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N]
  simp only [slopeBku_apply, offsetMinEsBku_apply, one_mul, Real.log_one, add_zero]
  have hoff : ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
      (Real.eulerMascheroniConstant -
        Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i)) =
      Real.eulerMascheroniConstant - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i) := by
    calc ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * (Real.eulerMascheroniConstant -
            Real.exp (tildeLamE lamE i) * Real.cauchyExpIntegral (-tildeLamE lamE i))
        = ∑ i ∈ multiIndexSet K N, (hypoMinWeight lamE i * Real.eulerMascheroniConstant -
            hypoMinWeight lamE i * Real.exp (tildeLamE lamE i) *
              Real.cauchyExpIntegral (-tildeLamE lamE i)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
            sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N, one_mul]
  rw [hoff]; ring

/-- High-SNR asymptotic ESR characterization for `MIN-ES-BKA` (Section VII-A,
`\label{l_infinity_min_with}`). -/
theorem tendsto_esr_minEsBka_asymp {N K : ℕ} [NeZero N] [NeZero K]
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N K s lamD lamE)
          (snrRatioMinEsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
            (canonicalBackhaulSE N K)) -
          slopeBka N s * (Real.log lamD⁻¹ - offsetMinEsBka N s lamE))
      (𝓝[>] 0) (𝓝 0) := by
  have hden : (1 - (1 - s) ^ N) ≠ 0 := (one_sub_one_sub_pow_pos hs0 hs1).ne'
  let M := (Finset.Icc 1 N).sigma fun n ↦ multiIndexSet K n
  let w : (Σ _ : ℕ, Fin K → ℕ) → ℝ := fun p ↦
    (Nat.choose N p.1 : ℝ) * (1 - s) ^ (N - p.1) * s ^ p.1 * hypoMinWeight lamE p.2
  have h := (tendsto_weighted_diff_sum M w (fun p ↦ tildeLamE lamE p.2) (fun _ ↦ 1)
    (fun p hp ↦ by
      rw [Finset.mem_sigma] at hp
      exact tildeLamE_pos hlamE_pos (by have := (Finset.mem_Icc.mp hp.1).1; omega) hp.2)
    (fun _ _ ↦ zero_lt_one)).const_mul (1 / Real.log 2)
  rw [mul_zero] at h
  have hwt : ∑ p ∈ M, w p = 1 - (1 - s) ^ N := by
    rw [Finset.sum_sigma]
    calc ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, w ⟨n, i⟩
        = ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i :=
          Finset.sum_congr rfl fun n _ ↦ by dsimp only [w]; rw [← Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj n, mul_one]
      _ = 1 - (1 - s) ^ N := sum_Icc_choose_pow_sub_mul_pow N s
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [(esr_canonical_joint_witness N K hs0.le hs1 hlamD hlamE_pos hlamE_inj).2.1, hwt]
  simp only [slopeBka_apply, offsetMinEsBka_apply, one_mul, Real.log_one, add_zero, M,
    Finset.sum_sigma, w]
  exact bka_slope_cancel hden

/-- High-SNR asymptotic ESR characterization for `TTS-BKU` (Section VII-B,
`\label{l_inf_tts_without}`). -/
theorem tendsto_esr_ttsBku_asymp {N K : ℕ} [NeZero N] [NeZero K]
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N K s lamD lamE)
          (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
            (canonicalBackhaulSE N K)) -
          slopeBku s * (Real.log lamD⁻¹ - offsetTtsBku N lamE))
      (𝓝[>] 0) (𝓝 0) := by
  let M := (Finset.Icc 1 N) ×ˢ (Finset.univ : Finset (Fin K))
  let w : ℕ × Fin K → ℝ := fun p ↦
    (Nat.choose N p.1 : ℝ) * (-1 : ℝ) ^ (p.1 + 1) * hypoDistinctWeight lamE p.2
  have h := (tendsto_weighted_diff_sum M w (fun p ↦ lamE p.2) (fun p ↦ (p.1 : ℝ))
    (fun p _ ↦ hlamE_pos p.2)
    (fun p hp ↦ Nat.cast_pos.mpr
      (by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1; omega)))
    |>.const_mul (s / Real.log 2)
  rw [mul_zero] at h
  have hwt : ∑ p ∈ M, w p = 1 := by
    rw [Finset.sum_product]
    calc ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, w (n, k)
        = ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
            ∑ k : Fin K, hypoDistinctWeight lamE k :=
          Finset.sum_congr rfl fun n _ ↦ by dsimp only [w]; rw [← Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) := by
          rw [sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj]; simp
      _ = 1 := sum_Icc_choose_neg_one_pow N
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [(esr_canonical_joint_witness N K hs0 hs1 hlamD hlamE_pos hlamE_inj).2.2.1, hwt, one_mul]
  simp only [slopeBku_apply, offsetTtsBku_apply, M, Finset.sum_product, w]
  have hwt' : ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k = 1 := by
    simpa [M, Finset.sum_product, w] using hwt
  have hterm : ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
        (Real.exp (lamE k + (n : ℝ) * lamD) * Real.cauchyExpIntegral (-(lamE k + (n : ℝ) * lamD)) -
          Real.exp ((n : ℝ) * lamD) * Real.cauchyExpIntegral (-((n : ℝ) * lamD))) =
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (-Real.exp ((n : ℝ) * lamD) * Real.cauchyExpIntegral (-((n : ℝ) * lamD)) +
            Real.exp (lamE k + (n : ℝ) * lamD) *
              Real.cauchyExpIntegral (-(lamE k + (n : ℝ) * lamD))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hoff : ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
        (Real.eulerMascheroniConstant + Real.log (n : ℝ) -
          Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) =
      Real.eulerMascheroniConstant + ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (Real.log (n : ℝ) - Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k)) := by
    calc ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
            (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
              (Real.eulerMascheroniConstant + Real.log (n : ℝ) -
                Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k))
        = ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
            ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
              Real.eulerMascheroniConstant +
              (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
                (Real.log (n : ℝ) - Real.exp (lamE k) * Real.cauchyExpIntegral (-lamE k))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [hwt', one_mul]
  rw [hterm, hoff]; ring

/-- High-SNR asymptotic ESR characterization for `TTS-BKA` (Section VII-B,
`\label{l_inf_tts_with}`). -/
theorem tendsto_esr_ttsBka_asymp {N K : ℕ} [NeZero N] [NeZero K]
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N K s lamD lamE)
          (snrRatioTtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
            (canonicalBackhaulSE N K)) -
          slopeBka N s * (Real.log lamD⁻¹ - offsetTtsBka N s lamE))
      (𝓝[>] 0) (𝓝 0) := by
  have hden : (1 - (1 - s) ^ N) ≠ 0 := (one_sub_one_sub_pow_pos hs0 hs1).ne'
  let M := (Finset.Icc 1 N).sigma fun n ↦ (Finset.univ : Finset (Fin K)) ×ˢ Finset.Icc 1 n
  let w : (Σ _ : ℕ, Fin K × ℕ) → ℝ := fun p ↦
    (Nat.choose N p.1 : ℝ) * (Nat.choose p.1 p.2.2 : ℝ) * (1 - s) ^ (N - p.1) * s ^ p.1 *
      (-1 : ℝ) ^ (p.2.2 + 1) * hypoDistinctWeight lamE p.2.1
  have h := (tendsto_weighted_diff_sum M w (fun p ↦ lamE p.2.1) (fun p ↦ (p.2.2 : ℝ))
    (fun p _ ↦ hlamE_pos p.2.1)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_product] at hp
      exact Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hp.2.2).1; omega)))
    |>.const_mul (1 / Real.log 2)
  rw [mul_zero] at h
  have hwt : ∑ p ∈ M, w p = 1 - (1 - s) ^ N := by
    simp only [M, Finset.sum_sigma, Finset.sum_product, w]
    calc ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
            (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k
        = ∑ n ∈ Finset.Icc 1 N, ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            ∑ k : Fin K, hypoDistinctWeight lamE k) *
              ∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          calc ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
                  (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
                    (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k
              = ∑ k : Fin K, ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
                  hypoDistinctWeight lamE k) *
                  ∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have : NeZero n := ⟨by have := (Finset.mem_Icc.mp hn).1; omega⟩
          rw [sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj, sum_Icc_choose_neg_one_pow n]
          ring
      _ = 1 - (1 - s) ^ N := sum_Icc_choose_pow_sub_mul_pow N s
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [(esr_canonical_joint_witness N K hs0.le hs1 hlamD hlamE_pos hlamE_inj).2.2.2.1, hwt]
  simp only [slopeBka_apply, offsetTtsBka_apply, M, Finset.sum_sigma, Finset.sum_product, w]
  have hterm : ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
      (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
        (Real.exp (lamE k + (q : ℝ) * lamD) * Real.cauchyExpIntegral (-(lamE k + (q : ℝ) * lamD)) -
          Real.exp ((q : ℝ) * lamD) * Real.cauchyExpIntegral (-((q : ℝ) * lamD))) =
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
          (-Real.exp ((q : ℝ) * lamD) * Real.cauchyExpIntegral (-((q : ℝ) * lamD)) +
            Real.exp (lamE k + (q : ℝ) * lamD) *
              Real.cauchyExpIntegral (-(lamE k + (q : ℝ) * lamD))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm]
  exact bka_slope_cancel hden

/-! ### High-SNR OTS Ratio CDFs and $K = 1$ Asymptotic ESR (Section VII-C) -/

private lemma map_prod_pi_eq_pi_prod_aux {ι : Type*} [Fintype ι] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (μ i).prod (ν i) := by
  let ψ : (ι → α) × (ι → β) → (ι → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hψ : Measurable ψ := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hψ (MeasurableSet.univ_pi hs))]
  have hslice : ∀ x : ι → α, (Measure.pi ν) (Prod.mk x ⁻¹' (ψ ⁻¹' Set.univ.pi s)) =
      ∏ i : ι, ν i (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (ψ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i := by ext y; simp [ψ]
    rw [hpre, Measure.pi_pi]
  simp_rw [hslice]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun i a ↦ ν i (Prod.mk a ⁻¹' s i))
    (fun i ↦ measurable_measure_prodMk_left (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm

private lemma cdf_ite_bool_one_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Bool} {X : Ω → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hB : HasLaw B (bernoulliBool s) P) (hX_meas : AEMeasurable X P)
    (hBX : IndepFun B X P) {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map fun ω ↦ if B ω then X ω else 1) y = (1 - s) + s * cdf (P.map X) y := by
  have hg : Measurable (fun p : Bool × ℝ ↦ if p.1 then p.2 else 1) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
  have hmeas : AEMeasurable (fun ω ↦ if B ω then X ω else 1) P :=
    hg.comp_aemeasurable (hB.aemeasurable.prodMk hX_meas)
  rw [MeasureTheory.Measure.cdf_map P _ hmeas y]
  have hpart : ((fun ω ↦ if B ω then X ω else 1) ⁻¹' Iic y) =
      {ω | B ω = false} ∪ ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases hBω : B ω <;> simp [hy]
  have hdisj : Disjoint {ω | B ω = false} ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) := by
    rw [Set.disjoint_left]; intro ω h1 h2
    exact Bool.false_ne_true (Eq.trans (Eq.symm h1) h2.1)
  have hmeas_T : NullMeasurableSet {ω | B ω = true} P :=
    hB.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton true)
  rw [hpart, measureReal_union₀
    (hmeas_T.inter (hX_meas.nullMeasurableSet_preimage measurableSet_Iic)) hdisj.aedisjoint]
  have hP_false : P.real {ω | B ω = false} = 1 - s := by
    have hpre : B ⁻¹' {false} = {ω | B ω = false} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton false), hB.map_eq, measureReal_def, bernoulliBool_apply_false s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)]
  have hP_true : P.real {ω | B ω = true} = s := by
    have hpre : B ⁻¹' {true} = {ω | B ω = true} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton true), hB.map_eq, measureReal_def, bernoulliBool_apply_true s,
      ENNReal.toReal_ofReal hs0]
  have hindep_sets : P ({ω | B ω = true} ∩ (X ⁻¹' Iic y)) =
      P {ω | B ω = true} * P (X ⁻¹' Iic y) :=
    hBX.measure_inter_preimage_eq_mul {true} (Iic y) (measurableSet_singleton true)
      measurableSet_Iic
  rw [hP_false, measureReal_def, hindep_sets, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hP_true, MeasureTheory.Measure.cdf_map P X hX_meas y]

private lemma measurable_sup'_fin_aux {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) := by
  have hsel : Measurable (fun x : α ↦ argMaxFin fun n ↦ f n x) := measurable_argMaxFin hf
  have hfun : (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) =
      fun x ↦ f (argMaxFin fun n ↦ f n x) x := by
    ext x; exact (apply_argMaxFin_eq_sup' fun n ↦ f n x).symm
  rw [hfun]; intro u hu
  have hpre : (fun x : α ↦ f (argMaxFin fun n ↦ f n x) x) ⁻¹' u =
      ⋃ n : Fin N, (f n ⁻¹' u) ∩ ((fun x : α ↦ argMaxFin fun m ↦ f m x) ⁻¹' {n}) := by
    ext x; simp [eq_comm]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hf n hu).inter (hsel (measurableSet_singleton n))

/-- Single-link high-SNR ratio CDF $\mathbb{P}[\Gamma_{\mathrm{SD}} / \Gamma_{\mathrm{SE}} \le x]$
for $x \ge 0$ (Section VII-C, `\label{gamma_r_high_snr}`). -/
theorem cdf_highSnrRatio_single_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {lamD : ℝ} {lamE : Fin K → ℝ}
    (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSD_law : HasLaw X (expMeasure lamD) P)
    (hSE_law : HasLaw Y (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hXY : IndepFun X Y P) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (highSnrRatio X Y)) x =
      1 - ∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k) := by
  let μ := expMeasure lamD
  let ν := TauCeti.Probability.hypoexponentialMeasure lamE
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hlamD
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  have hY_pos : ∀ᵐ ω ∂P, 0 < Y ω := ae_of_ae_map hSE_law.aemeasurable (by
    rw [hSE_law.map_eq]; exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE)
  rw [MeasureTheory.Measure.cdf_map P (highSnrRatio X Y)
    (hSD_law.aemeasurable.div hSE_law.aemeasurable) x]
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := hXY.hasLaw_prod hSD_law hSE_law
  have hset : (highSnrRatio X Y ⁻¹' Iic x) =ᵐ[P] {ω | X ω ≤ x * Y ω} := by
    filter_upwards [hY_pos] with ω hω
    simp only [Set.mem_preimage, Set.mem_Iic, highSnrRatio_apply]
    exact div_le_iff₀ hω
  rw [measureReal_congr hset]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ x * p.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_fst (measurable_const.mul measurable_snd)
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' S = {ω | X ω ≤ x * Y ω} := rfl
  rw [← hpre, ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable hS_meas, hpair.map_eq]
  have hint_cdf : Integrable (fun y : ℝ ↦ cdf μ (x * y)) ν := by
    refine Integrable.of_bound
      ((monotone_cdf μ).measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  have hlint_eq : ∫⁻ y, ENNReal.ofReal (cdf μ (x * y)) ∂ν = (μ.prod ν) S := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_congr fun y ↦ ?_
    have hslice : (fun z : ℝ ↦ (z, y)) ⁻¹' S = Iic (x * y) := by ext z; simp [S]
    rw [hslice, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hreal := congrArg ENNReal.toReal hlint_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf (ae_of_all _ fun y ↦ cdf_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ cdf_nonneg _ _)] at hreal
  rw [measureReal_def, ← hreal]
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hcdf0 : ∀ y : ℝ, cdf μ (0 * y) = 0 := fun y ↦ by simp [μ, cdf_expMeasure_eq hlamD]
    simp_rw [hcdf0, integral_zero, mul_zero, zero_add]
    have hsum1 : ∑ k : Fin K, hypoDistinctPDFWeight lamE k / lamE k = 1 := by
      calc ∑ k : Fin K, hypoDistinctPDFWeight lamE k / lamE k
          = ∑ k : Fin K, hypoDistinctWeight lamE k := Finset.sum_congr rfl fun k _ ↦ by
            rw [hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne',
              mul_div_cancel_left₀ _ (hlamE_pos k).ne']
        _ = 1 := sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj
    rw [hsum1, sub_self]
  · have hcongr : ∫ y, cdf μ (x * y) ∂ν =
        ∫ y, cdf (expMeasure (lamD * x)) (1 * (y + 1) - 1) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE] with y hy
      have hxy : 0 ≤ x * y := mul_nonneg hx_pos.le hy.le
      have h1y : 0 ≤ 1 * (y + 1) - 1 := by linarith
      rw [cdf_expMeasure_eq hlamD, cdf_expMeasure_eq (mul_pos hlamD hx_pos)]
      simp only [hxy, h1y, ↓reduceIte]; congr 2; ring
    rw [hcongr, integral_exp_hypo_cdf_comp_mul_add_sub hlamE_pos hlamE_inj (mul_pos hlamD hx_pos)
      le_rfl]
    simp

private lemma cdf_maxHighSnrRatio_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ}
    (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hSD_SE : IndepFun (fun ω n ↦ SD n ω) (fun ω n ↦ SE n ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦
        highSnrRatio (SD n) (SE n) ω)) x =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let μD := expMeasure lamD
  let μE := TauCeti.Probability.hypoexponentialMeasure lamE
  have hmD : AEMeasurable (fun ω n ↦ SD n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable
  have hmE : AEMeasurable (fun ω n ↦ SE n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable
  have hmapDE : P.map (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) =
      (Measure.pi fun _ : Fin N ↦ μD).prod (Measure.pi fun _ : Fin N ↦ μE) := by
    rw [hSD_SE.map_prod_eq_prod_map_map hmD hmE,
      hSD_indep.map_fun_eq_pi_map fun n ↦ (hSD_law n).aemeasurable,
      hSE_indep.map_fun_eq_pi_map fun n ↦ (hSE_law n).aemeasurable]
    congr 1 <;> congr 1 <;> funext n
    · exact (hSD_law n).map_eq
    · exact (hSE_law n).map_eq
  let ψ : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ × ℝ) := fun p n ↦ (p.1 n, p.2 n)
  have hψ : Measurable ψ := Measurable.of_eval fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  have hmap_pairs : P.map (fun ω n ↦ (SD n ω, SE n ω)) =
      Measure.pi fun _ : Fin N ↦ μD.prod μE := by
    have hcomp : (fun ω n ↦ (SD n ω, SE n ω)) =
        ψ ∘ fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hmD.prodMk hmE),
      hmapDE, map_prod_pi_eq_pi_prod_aux]
  have hpair_law : ∀ n : Fin N, HasLaw (fun ω ↦ (SD n ω, SE n ω)) (μD.prod μE) P := fun n ↦ by
    refine ⟨(hSD_law n).aemeasurable.prodMk (hSE_law n).aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ (SD n ω, SE n ω)) =
        (fun f : Fin N → ℝ × ℝ ↦ f n) ∘ fun ω m ↦ (SD m ω, SE m ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      (aemeasurable_pi_iff.mpr fun m ↦ (hSD_law m).aemeasurable.prodMk (hSE_law m).aemeasurable),
      hmap_pairs, (measurePreserving_eval (fun _ : Fin N ↦ μD.prod μE) n).map_eq]
  have hpair_indep : iIndepFun (fun n ω ↦ (SD n ω, SE n ω)) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hpair_law n).aemeasurable, hmap_pairs]
    congr 1; funext n; exact (hpair_law n).map_eq.symm
  let r : ℝ × ℝ → ℝ := fun p ↦ p.1 / p.2
  have hr : Measurable r := measurable_fst.div measurable_snd
  let μR : Measure ℝ := (μD.prod μE).map r
  let _ : IsProbabilityMeasure μR := ⟨by
    rw [Measure.map_apply hr MeasurableSet.univ]; exact measure_univ⟩
  have hR_indep : iIndepFun (fun n ↦ highSnrRatio (SD n) (SE n)) P :=
    hpair_indep.comp (fun _ ↦ r) (fun _ ↦ hr)
  have hR_law : ∀ n : Fin N, HasLaw (highSnrRatio (SD n) (SE n)) μR P := fun n ↦ by
    refine ⟨hr.comp_aemeasurable (hpair_law n).aemeasurable, ?_⟩
    have hcomp : highSnrRatio (SD n) (SE n) = r ∘ fun ω ↦ (SD n ω, SE n ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hpair_law n).aemeasurable,
      (hpair_law n).map_eq]
  let n0 : Fin N := ⟨0, NeZero.pos N⟩
  have hcdf_single : cdf μR x =
      1 - ∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k) := by
    rw [← (hR_law n0).map_eq]
    exact cdf_highSnrRatio_single_eq hlamD hlamE_pos hlamE_inj (hSD_law n0) (hSE_law n0)
      (hSD_SE.comp (measurable_pi_apply n0) (measurable_pi_apply n0)) hx
  rw [TauCeti.Probability.cdf_max_iid hR_indep hR_law x,
    Fintype.card_fin, hcdf_single, one_sub_pow_eq_sum_Icc]

private lemma measurable_highSnrOtsBku_tuple (N : ℕ) [NeZero N] :
    Measurable (highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) := by
  let ratio0 : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n de ↦ de.1 n / de.2 n
  have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).div
      ((measurable_pi_apply n).comp measurable_snd)
  let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFin fun n ↦ ratio0 n p.2
  have hsel_meas : Measurable sel := (measurable_argMaxFin hratio0_meas).comp measurable_snd
  have hb_meas : Measurable (fun p : CanonicalChannelTuple N ↦ p.1 (sel p)) := by
    intro u hu
    have hpre : (fun p : CanonicalChannelTuple N ↦ p.1 (sel p)) ⁻¹' u =
        ⋃ n : Fin N, ((fun p : CanonicalChannelTuple N ↦ p.1 n) ⁻¹' u) ∩ (sel ⁻¹' {n}) := by
      ext p; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (((measurable_pi_apply n).comp measurable_fst) hu).inter
        (hsel_meas (measurableSet_singleton n))
  have hR_eq : highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n) = fun p ↦
      if p.1 (sel p) then Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n p.2 else 1 := by
    ext p
    simp only [highSnrOtsBku_apply, highSnrRatio_apply, sel, ratio0]
    rw [apply_argMaxFin_eq_sup' (fun n ↦ p.2.1 n / p.2.2 n)]
  rw [hR_eq]
  exact Measurable.ite (hb_meas (measurableSet_singleton true))
    ((measurable_sup'_fin_aux hratio0_meas).comp measurable_snd) measurable_const

private lemma measurable_highSnrOtsBka_tuple (N : ℕ) :
    Measurable (highSnrOtsBka (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) := by
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hg_sum : highSnrOtsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMaxFinset A hA fun n ↦ highSnrRatio (d0 n) (e0 n) p
            highSnrRatio (d0 nStar) (e0 nStar) p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huniq h]; rfl
    · intro A _ hne
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd ((activeTransmitters_eq_iff p.1 A).mpr heq).symm hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hg_sum]
  refine Finset.measurable_sum Finset.univ fun A _ ↦
    Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    let ratio0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ d0 n p / e0 n p
    have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).div
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFinset A hA fun n ↦ ratio0 n p
    have hsel_meas : Measurable sel := measurable_argMaxFinset A hA hratio0_meas
    have hcoord : ∀ f : Fin N → CanonicalChannelTuple N → ℝ, (∀ n, Measurable (f n)) →
        Measurable (fun p : CanonicalChannelTuple N ↦ f (sel p) p) := fun f hf u hu ↦ by
      have hpre : (fun p : CanonicalChannelTuple N ↦ f (sel p) p) ⁻¹' u =
          ⋃ n : Fin N, (f n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦ (hf n hu).inter (hsel_meas (measurableSet_singleton n))
    exact (hcoord d0 fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
      |>.div
      (hcoord e0 fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
  · simp only [hA, ↓reduceDIte]; exact measurable_const

/-- High-SNR CDF of `highSnrOtsBku` at any $x \ge 1$ (Section VII-C,
`\label{gamma_ots_high_snr}`). -/
theorem cdf_highSnrOtsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {x : ℝ} (hx : 1 ≤ x) :
    cdf (P.map (highSnrOtsBku B SD SE)) x =
      1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let ratio0 : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n de ↦ de.1 n / de.2 n
  have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).div
      ((measurable_pi_apply n).comp measurable_snd)
  let σ : (Fin N → ℝ) × (Fin N → ℝ) → Fin N := fun de ↦ argMaxFin fun n ↦ ratio0 n de
  let rMax : (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun de ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n de
  have hrMax_meas : Measurable rMax := measurable_sup'_fin_aux hratio0_meas
  have hrm : Measurable (fun p : CanonicalChannelTuple N ↦ rMax p.2) :=
    hrMax_meas.comp measurable_snd
  let Φ : Ω → CanonicalChannelTuple N :=
    fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)
  have hΦ_aemeas : AEMeasurable Φ P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_Φ : P.map Φ = Q :=
    map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  have hmap_eq : P.map (highSnrOtsBku B SD SE) =
      Q.map (highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
        (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) := by
    have hcomp : highSnrOtsBku B SD SE =
        (highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
          (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) ∘ Φ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_highSnrOtsBku_tuple N).aemeasurable hΦ_aemeas, hmap_Φ]
  have hR_eq : highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n) = fun p ↦ if p.1 (σ p.2) then rMax p.2 else 1 := by
    ext p; simp only [highSnrOtsBku_apply, highSnrRatio_apply, σ, rMax, ratio0]
    rw [apply_argMaxFin_eq_sup' (fun n ↦ p.2.1 n / p.2.2 n)]
  have hb0_meas : ∀ n : Fin N, Measurable (fun p : CanonicalChannelTuple N ↦ p.1 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hb0_law : ∀ n : Fin N, HasLaw (fun p : CanonicalChannelTuple N ↦ p.1 n)
      (bernoulliBool s) Q := fun n ↦ by
    refine ⟨(hb0_meas n).aemeasurable, ?_⟩
    have hcomp : (fun p : CanonicalChannelTuple N ↦ p.1 n) =
        (fun f : Fin N → Bool ↦ f n) ∘ Prod.fst := rfl
    dsimp only [Q]
    rw [hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map (measurable_pi_apply n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool s) n).map_eq]
  have hb0_indep : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ p.1 n)
      (fun p : CanonicalChannelTuple N ↦ p.2) Q := by
    dsimp only [Q]; rw [canonicalChannelMeasure_def]
    exact indepFun_prod measurable_id measurable_id
  obtain ⟨hbStar_law, hbStar_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
    hb0_meas hb0_law measurable_snd hb0_indep (measurable_argMaxFin hratio0_meas)
  have hmap_rMax : Q.map (fun p : CanonicalChannelTuple N ↦ rMax p.2) =
      P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦
        highSnrRatio (SD n) (SE n) ω) := by
    have hcomp : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦
        highSnrRatio (SD n) (SE n) ω) = (fun p : CanonicalChannelTuple N ↦ rMax p.2) ∘ Φ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hrm.aemeasurable hΦ_aemeas, hmap_Φ]
  rw [hmap_eq, hR_eq,
    cdf_ite_bool_one_aux hs0 hs1 hbStar_law hrm.aemeasurable
      (hbStar_indep.comp measurable_id hrMax_meas) hx,
    hmap_rMax,
    cdf_maxHighSnrRatio_eq hlamD hlamE_pos hlamE_inj hSD_indep hSD_law hSE_indep hSE_law
      (hSD_BSE.comp measurable_id measurable_snd) (zero_le_one.trans hx)]
  ring

/-- High-SNR CDF of `highSnrOtsBka` at any $x \ge 1$ (Section VII-C). -/
theorem cdf_highSnrOtsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {x : ℝ} (hx : 1 ≤ x) :
    cdf (P.map (highSnrOtsBka B SD SE)) x =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let μT : Measure (Bool × ℝ × ℝ) :=
    (bernoulliBool s).prod ((expMeasure lamD).prod
      (TauCeti.Probability.hypoexponentialMeasure lamE))
  let g : Bool × ℝ × ℝ → ℝ := fun t ↦ if t.1 then t.2.1 / t.2.2 else 1
  have hg_meas : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((measurable_fst.comp measurable_snd).div (measurable_snd.comp measurable_snd))
      measurable_const
  let μG : Measure ℝ := μT.map g
  let _ : IsProbabilityMeasure μG := ⟨by
    rw [Measure.map_apply hg_meas MeasurableSet.univ]; exact measure_univ⟩
  let G : Fin N → Ω → ℝ := fun n ω ↦ if B n ω then highSnrRatio (SD n) (SE n) ω else 1
  have hle_iff : ∀ ω : Ω, highSnrOtsBka B SD SE ω ≤ x ↔ ∀ n : Fin N, G n ω ≤ x := fun ω ↦ by
    simp only [highSnrOtsBka_apply, G]
    by_cases hS : (activeTransmitters B ω).Nonempty
    · simp only [hS, ↓reduceDIte]
      rw [apply_argMaxFinset_eq_sup' (activeTransmitters B ω) hS
        (fun n ↦ highSnrRatio (SD n) (SE n) ω), Finset.sup'_le_iff]
      refine ⟨fun h n ↦ ?_, fun h n hn ↦ by simpa [(Finset.mem_filter.mp hn).2] using h n⟩
      cases hBn : B n ω
      · simpa using hx
      · simpa using h n (by simp [activeTransmitters_apply, hBn])
    · simp only [hS, ↓reduceDIte, hx, true_iff]
      intro n; cases hBn : B n ω
      · simpa using hx
      · exact absurd ⟨n, by simp [activeTransmitters_apply, hBn]⟩ hS
  have hΦ_aemeas : AEMeasurable (fun ω : Ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hG_aemeas : AEMeasurable (fun ω n ↦ G n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦
      hg_meas.comp_aemeasurable
        ((hB_law n).aemeasurable.prodMk ((hSD_law n).aemeasurable.prodMk (hSE_law n).aemeasurable))
  have hmap_G : P.map (fun ω n ↦ G n ω) = Measure.pi fun _ : Fin N ↦ μG := by
    have hmap_Φ : P.map (fun ω : Ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) =
        canonicalChannelMeasure N s lamD lamE :=
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
    let ψ1 : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ × ℝ) := fun de n ↦ (de.1 n, de.2 n)
    have hψ1 : Measurable ψ1 := Measurable.of_eval fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    let ψ2 : (Fin N → Bool) × (Fin N → ℝ × ℝ) → (Fin N → Bool × ℝ × ℝ) :=
      fun p n ↦ (p.1 n, p.2 n)
    have hψ2 : Measurable ψ2 := Measurable.of_eval fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    let ψG : (Fin N → Bool × ℝ × ℝ) → (Fin N → ℝ) := fun f n ↦ g (f n)
    have hψG : Measurable ψG := Measurable.of_eval fun n ↦ hg_meas.comp (measurable_pi_apply n)
    have hcomp : (fun ω n ↦ G n ω) = (ψG ∘ ψ2 ∘ Prod.map id ψ1) ∘
        fun ω : Ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω) := rfl
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable
        (hψG.comp (hψ2.comp (measurable_id.prodMap hψ1))).aemeasurable hΦ_aemeas,
      hmap_Φ, canonicalChannelMeasure_def,
      ← Measure.map_map hψG (hψ2.comp (measurable_id.prodMap hψ1)),
      ← Measure.map_map hψ2 (measurable_id.prodMap hψ1),
      ← Measure.map_prod_map _ _ measurable_id hψ1, Measure.map_id,
      map_prod_pi_eq_pi_prod_aux, map_prod_pi_eq_pi_prod_aux]
    refine (Measure.pi_eq fun s' hs' ↦ ?_).symm
    rw [Measure.map_apply hψG (MeasurableSet.univ_pi hs')]
    have hpre : ψG ⁻¹' Set.univ.pi s' = Set.univ.pi fun n ↦ g ⁻¹' s' n := by ext f; simp [ψG]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun n _ ↦ (Measure.map_apply hg_meas (hs' n)).symm
  have hcdf_G : cdf μG x =
      1 - s * ∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k) := by
    have hB_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.1) (bernoulliBool s) μT :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hD_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.2.1) (expMeasure lamD) μT := by
      refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
      have hcomp : (fun t : Bool × ℝ × ℝ ↦ t.2.1) = Prod.fst ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    have hE_T : HasLaw (fun t : Bool × ℝ × ℝ ↦ t.2.2)
        (TauCeti.Probability.hypoexponentialMeasure lamE) μT := by
      refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
      have hcomp : (fun t : Bool × ℝ × ℝ ↦ t.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
    have hB_ratio_T : IndepFun (fun t : Bool × ℝ × ℝ ↦ t.1)
        (highSnrRatio (fun t ↦ t.2.1) (fun t ↦ t.2.2)) μT :=
      (indepFun_prod measurable_id measurable_id).comp measurable_id
        (measurable_fst.div measurable_snd)
    have hD_E_T : IndepFun (fun t : Bool × ℝ × ℝ ↦ t.2.1) (fun t ↦ t.2.2) μT :=
      (indepFun_prod_mid (bernoulliBool s) (expMeasure lamD)
        (TauCeti.Probability.hypoexponentialMeasure lamE)).comp measurable_id measurable_snd
    have hratio_meas : AEMeasurable
        (highSnrRatio (fun t : Bool × ℝ × ℝ ↦ t.2.1) (fun t ↦ t.2.2)) μT :=
      hD_T.aemeasurable.div hE_T.aemeasurable
    have hμG_eq : μG = μT.map (fun t ↦ if t.1 then
        highSnrRatio (fun t ↦ t.2.1) (fun t ↦ t.2.2) t else 1) := rfl
    rw [hμG_eq, cdf_ite_bool_one_aux hs0 hs1 hB_T hratio_meas hB_ratio_T hx,
      cdf_highSnrRatio_single_eq hlamD hlamE_pos hlamE_inj hD_T hE_T hD_E_T (zero_le_one.trans hx)]
    ring
  rw [MeasureTheory.Measure.cdf_map P (highSnrOtsBka B SD SE)
    ((measurable_highSnrOtsBka_tuple N).comp_aemeasurable hΦ_aemeas) x]
  have hpre_eq : highSnrOtsBka B SD SE ⁻¹' Iic x =
      (fun ω n ↦ G n ω) ⁻¹' Set.univ.pi (fun _ : Fin N ↦ Iic x) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ_pi]; exact hle_iff ω
  rw [hpre_eq, ← map_measureReal_apply_of_aemeasurable hG_aemeas
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic),
    hmap_G, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real, hcdf_G, one_sub_pow_eq_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring

private lemma integrableOn_pow_div_mul_add_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ a ^ n / (x * (x + a) ^ n)) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul a)
    |>.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hpos : 0 < x + a := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow1 : a ^ (n - 1) ≤ (x + a) ^ (n - 1) := pow_le_pow_left₀ ha.le (by linarith) _
  have hpow_eq : (x + a) ^ n = (x + a) ^ (n - 1) * (x + a) := by rw [← pow_succ]; congr 1; omega
  have hpow_a : a ^ n = a ^ (n - 1) * a := by rw [← pow_succ]; congr 1; omega
  have hden : x * (a ^ (n - 1) * x) ≤ x * (x + a) ^ n := by
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpow1 (by linarith) (by linarith) (by positivity)) (by linarith)
  calc a ^ n / (x * (x + a) ^ n)
      ≤ a ^ n / (x * (a ^ (n - 1) * x)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = a * x ^ (-2 : ℝ) := by
        rw [hpow_a, show (-2 : ℝ) = -((2 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast]
        have ha1 : a ^ (n - 1) ≠ 0 := by positivity
        have hx0 : x ≠ 0 := by linarith
        field_simp [ha1, hx0]

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (M : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ m ∈ M, IntegrableOn (f m) (Ioi 1)) :
    IntegrableOn (fun x : ℝ ↦ ∑ m ∈ M, f m x) (Ioi 1) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun x : ℝ ↦ ∑ m ∈ insert a s, f m x) = f a + fun x : ℝ ↦ ∑ m ∈ s, f m x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_Ioi {ι : Type*} (M : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ m ∈ M, IntegrableOn (f m) (Ioi 1)) :
    ∫ x in Ioi (1 : ℝ), ∑ m ∈ M, f m x = ∑ m ∈ M, ∫ x in Ioi (1 : ℝ), f m x := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

private lemma measurable_sumLinks (N K : ℕ) :
    Measurable (fun (g : Fin N → Fin K → ℝ) n ↦ ∑ k : Fin K, g n k) :=
  Measurable.of_eval fun n ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).comp (measurable_pi_apply n)

private lemma esr_k1_of_cdf_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} (hr_meas : AEMeasurable r P)
    (hr_nonneg : ∀ᵐ ω ∂P, 0 ≤ r ω) (N : ℕ) (w : ℕ → ℝ) {lamD lamE1 : ℝ}
    (hlamD : 0 < lamD) (hlamE1 : 0 < lamE1)
    (hcdf : ∀ x : ℝ, 1 ≤ x →
      cdf (P.map r) x = 1 - ∑ n ∈ Finset.Icc 1 N, w n * (lamE1 / (lamD * x + lamE1)) ^ n) :
    esr P r = (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, w n *
      ∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n) := by
  let a := lamE1 / lamD
  have ha : 0 < a := div_pos hlamE1 hlamD
  let term : ℕ → ℝ → ℝ := fun n x ↦ w n * (a ^ n / (x * (x + a) ^ n))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (term n) (Ioi 1) :=
    fun n hn ↦ (integrableOn_pow_div_mul_add_pow ha (Finset.mem_Icc.mp hn).1).const_mul (w n)
  have hcongr : ∀ x ∈ Ioi (1 : ℝ), (1 - cdf (P.map r) x) / x = ∑ n ∈ Finset.Icc 1 N, term n x := by
    intro x (hx : 1 < x)
    rw [hcdf x hx.le]
    simp only [sub_sub_cancel, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfrac : lamE1 / (lamD * x + lamE1) = a / (x + a) := by
      dsimp only [a]
      have hden1 : lamD * x + lamE1 ≠ 0 := by positivity
      have hden2 : x + lamE1 / lamD ≠ 0 := by positivity
      field_simp [hlamD.ne', hden1, hden2]
    rw [hfrac, div_pow]; dsimp only [term]; ring
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map r) x) / x) (volume.restrict (Ioi 1)) :=
    (integrableOn_finset_sum_Ioi _ hterm_int).congr_fun
      (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi
  rw [esr_eq_integral_cdf hr_meas hr_nonneg hint, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finset_sum_Ioi _ hterm_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ integral_const_mul (w n) _

private lemma tendsto_weighted_k1_integral_sum (N : ℕ) (w : ℕ → ℝ) {lamE1 : ℝ}
    (hlamE1 : 0 < lamE1) :
    Tendsto
      (fun lamD : ℝ ↦
        (∑ n ∈ Finset.Icc 1 N, w n *
          ∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n)) -
        ((∑ n ∈ Finset.Icc 1 N, w n) * (Real.log lamD⁻¹ - Real.log lamE1⁻¹) -
          ∑ n ∈ Finset.Icc 1 N, w n * harmonicReal (n - 1)))
      (𝓝[>] 0) (𝓝 0) := by
  have hratio : Tendsto (fun lamD : ℝ ↦ lamE1 / lamD) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hlamE1 tendsto_inv_nhdsGT_zero
  have h := tendsto_finset_sum_zero (Finset.Icc 1 N) fun n hn ↦ by
    have ht := ((tendsto_integral_Ioi_one_div_mul_add_pow n
      (Finset.mem_Icc.mp hn).1).comp hratio).const_mul (w n)
    rwa [mul_zero] at ht
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  have hlog : Real.log (lamE1 / lamD) = Real.log lamD⁻¹ - Real.log lamE1⁻¹ := by
    rw [Real.log_div hlamE1.ne' hlamD.ne', Real.log_inv, Real.log_inv]; ring
  rw [Finset.sum_mul]
  calc ∑ n ∈ Finset.Icc 1 N, w n *
          ((∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n)) -
            (Real.log (lamE1 / lamD) - ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹))
      = ∑ n ∈ Finset.Icc 1 N,
          (w n * (∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n)) -
            w n * (Real.log lamD⁻¹ - Real.log lamE1⁻¹) + w n * harmonicReal (n - 1)) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [hlog, harmonicReal_apply]; ring
    _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma aemeasurable_canonical_triple (N : ℕ) {s lamD lamE1 : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE1 : 0 < lamE1) :
    AEMeasurable (fun ω : CanonicalBackhaulOmega N 1 ↦
      (fun n ↦ canonicalBackhaulB N 1 n ω, fun n ↦ canonicalBackhaulSD N 1 n ω,
        fun n ↦ canonicalBackhaulSE N 1 n ω))
      (canonicalBackhaulMeasure N 1 s lamD ![lamE1]) := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![lamE1] : Fin 1 → ℝ) k := Fin.forall_fin_one.mpr hlamE1
  exact (aemeasurable_pi_iff.mpr fun n ↦
      (hasLaw_canonicalBackhaulB N 1 hs0 hs1 hlamD hlamE_pos n).aemeasurable).prodMk
    ((aemeasurable_pi_iff.mpr fun n ↦
        (hasLaw_canonicalBackhaulSD N 1 hs0 hs1 hlamD hlamE_pos n).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun n ↦
        (hasLaw_canonicalBackhaulSE N 1 hs0 hs1 hlamD hlamE_pos n).aemeasurable))

/-- High-SNR asymptotic ESR characterization for `OTS-BKU` with $K = 1$ (Section VII-C,
`\label{erg_asym_ots_k1}` and `\label{l_inf_ots_without}`). -/
theorem tendsto_esr_highSnrOtsBku_k1_asymp {N : ℕ} [NeZero N] {s lamE1 : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamE1 : 0 < lamE1) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N 1 s lamD ![lamE1])
          (highSnrOtsBku (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
            (canonicalBackhaulSE N 1)) -
          slopeBku s * (Real.log lamD⁻¹ - offsetOtsBkuK1 N lamE1))
      (𝓝[>] 0) (𝓝 0) := by
  let w : ℕ → ℝ := fun n ↦ (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1)
  have h := (tendsto_weighted_k1_integral_sum N w hlamE1).const_mul (s / Real.log 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  have hlamE_pos : ∀ k : Fin 1, 0 < (![lamE1] : Fin 1 → ℝ) k := Fin.forall_fin_one.mpr hlamE1
  have hlamE_inj : Function.Injective (![lamE1] : Fin 1 → ℝ) := fun i j _ ↦ Subsingleton.elim i j
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N 1 hs0 hs1 hlamD hlamE_pos
  have hmeas : AEMeasurable (highSnrOtsBku (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
      (canonicalBackhaulSE N 1)) (canonicalBackhaulMeasure N 1 s lamD ![lamE1]) :=
    (measurable_highSnrOtsBku_tuple N).comp_aemeasurable
      (aemeasurable_canonical_triple N hs0 hs1 hlamD hlamE1)
  have hnonneg : ∀ᵐ ω ∂canonicalBackhaulMeasure N 1 s lamD ![lamE1],
      0 ≤ highSnrOtsBku (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
        (canonicalBackhaulSE N 1) ω := by
    filter_upwards [ae_nonneg_canonicalBackhaulSD N 1 hs0 hs1 hlamD hlamE_pos,
      ae_nonneg_canonicalBackhaulSE N 1 hs0 hs1 hlamD hlamE_pos] with ω hD hE
    simp only [highSnrOtsBku_apply, highSnrRatio_apply]
    split_ifs <;> [exact div_nonneg (hD _) (hE _); exact zero_le_one]
  have hesr := esr_k1_of_cdf_sum_eq hmeas hnonneg N (fun n ↦ s * w n) hlamD hlamE1 fun x hx ↦ by
    rw [cdf_highSnrOtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      (iIndepFun_canonicalBackhaulB N 1 hs0 hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulB N 1 hs0 hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSD N 1 hs0 hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSD N 1 hs0 hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSE N 1 hs0 hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSE N 1 hs0 hs1 hlamD hlamE_pos)
      ((indepFun_canonicalBackhaul_B_SD_SE N 1 hs0 hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks N 1)))
      ((indepFun_canonicalBackhaul_SD_B_SE N 1 hs0 hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks N 1))) hx]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [Finset.mul_sum, Fin.sum_univ_one, hypoDistinctPDFWeight_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, herase, Finset.prod_empty, div_one, w, mul_assoc]
  rw [hesr, sum_Icc_choose_neg_one_pow N]
  have hpull : ∑ n ∈ Finset.Icc 1 N, s * w n *
      ∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n) =
      s * ∑ n ∈ Finset.Icc 1 N, w n *
        ∫ x in Ioi (1 : ℝ), (lamE1 / lamD) ^ n / (x * (x + lamE1 / lamD) ^ n) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; simp only [slopeBku_apply, offsetOtsBkuK1_apply, w]; ring

/-- High-SNR asymptotic ESR characterization for `OTS-BKA` with $K = 1$ (Section VII-C,
`\label{l_inf_ots_with}`). -/
theorem tendsto_esr_highSnrOtsBka_k1_asymp {N : ℕ} [NeZero N] {s lamE1 : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlamE1 : 0 < lamE1) :
    Tendsto
      (fun lamD : ℝ ↦
        esr (canonicalBackhaulMeasure N 1 s lamD ![lamE1])
          (highSnrOtsBka (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
            (canonicalBackhaulSE N 1)) -
          slopeBka N s * (Real.log lamD⁻¹ - offsetOtsBkaK1 N s lamE1))
      (𝓝[>] 0) (𝓝 0) := by
  have hden : (1 - (1 - s) ^ N) ≠ 0 := (one_sub_one_sub_pow_pos hs0 hs1).ne'
  let w : ℕ → ℝ := fun n ↦ (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n
  have h := (tendsto_weighted_k1_integral_sum N w hlamE1).const_mul (1 / Real.log 2)
  rw [mul_zero] at h
  have hwt : ∑ n ∈ Finset.Icc 1 N, w n = 1 - (1 - s) ^ N := by
    dsimp only [w]; linarith [one_sub_pow_eq_sum_Icc s N]
  have hharm : (1 - (1 - s) ^ N) * ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n / (1 - (1 - s) ^ N) *
        harmonicReal (n - 1) =
      ∑ n ∈ Finset.Icc 1 N, w n * harmonicReal (n - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; field_simp [hden]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  have hlamE_pos : ∀ k : Fin 1, 0 < (![lamE1] : Fin 1 → ℝ) k := Fin.forall_fin_one.mpr hlamE1
  have hlamE_inj : Function.Injective (![lamE1] : Fin 1 → ℝ) := fun i j _ ↦ Subsingleton.elim i j
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N 1 hs0.le hs1 hlamD hlamE_pos
  have hmeas : AEMeasurable (highSnrOtsBka (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
      (canonicalBackhaulSE N 1)) (canonicalBackhaulMeasure N 1 s lamD ![lamE1]) :=
    (measurable_highSnrOtsBka_tuple N).comp_aemeasurable
      (aemeasurable_canonical_triple N hs0.le hs1 hlamD hlamE1)
  have hnonneg : ∀ᵐ ω ∂canonicalBackhaulMeasure N 1 s lamD ![lamE1],
      0 ≤ highSnrOtsBka (canonicalBackhaulB N 1) (canonicalBackhaulSD N 1)
        (canonicalBackhaulSE N 1) ω := by
    filter_upwards [ae_nonneg_canonicalBackhaulSD N 1 hs0.le hs1 hlamD hlamE_pos,
      ae_nonneg_canonicalBackhaulSE N 1 hs0.le hs1 hlamD hlamE_pos] with ω hD hE
    simp only [highSnrOtsBka_apply, highSnrRatio_apply]
    split_ifs <;> [exact div_nonneg (hD _) (hE _); exact zero_le_one]
  have hesr := esr_k1_of_cdf_sum_eq hmeas hnonneg N w hlamD hlamE1 fun x hx ↦ by
    rw [cdf_highSnrOtsBka_eq hs0.le hs1 hlamD hlamE_pos hlamE_inj
      (iIndepFun_canonicalBackhaulB N 1 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulB N 1 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSD N 1 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSD N 1 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSE N 1 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSE N 1 hs0.le hs1 hlamD hlamE_pos)
      ((indepFun_canonicalBackhaul_B_SD_SE N 1 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks N 1)))
      ((indepFun_canonicalBackhaul_SD_B_SE N 1 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks N 1))) hx]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [Fin.sum_univ_one, hypoDistinctPDFWeight_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, herase, Finset.prod_empty, div_one, w]
  rw [hesr, hwt, ← hharm]; simp only [slopeBka_apply, offsetOtsBkaK1_apply]; ring

/-! ### High-SNR Slope and Offset Comparison Theorems -/

/-- For $N \ge 1$ and $s \in [0, 1]$, the BKA high-SNR slope is at least the BKU slope
(Section VII, `BACKHAUL_BW.tex:1009-1012`). -/
theorem slopeBku_le_slopeBka {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    slopeBku s ≤ slopeBka N s := by
  simp only [slopeBku_apply, slopeBka_apply]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hpow : (1 - s) ^ N ≤ 1 - s := by
    simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hs1) (by linarith) hN
  linarith

/-- For $N \ge 2$ and $0 < s < 1$, the BKA high-SNR slope is strictly larger than the BKU slope
(Section VII, `BACKHAUL_BW.tex:1009-1012`). -/
theorem slopeBku_lt_slopeBka {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    slopeBku s < slopeBka N s := by
  simp only [slopeBku_apply, slopeBka_apply]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos one_lt_two)
  have hpow : (1 - s) ^ N < 1 - s := by
    simpa using pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hs1) (by linarith) (by omega : 1 < N)
  linarith

/-- The BKA high-SNR slope is bounded above by $1 / \ln 2$ for $s \le 1$
(Section VII, `BACKHAUL_BW.tex:1009`). -/
theorem slopeBka_le_max {N : ℕ} {s : ℝ} (hs1 : s ≤ 1) : slopeBka N s ≤ 1 / Real.log 2 := by
  simp only [slopeBka_apply]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hpow : 0 ≤ (1 - s) ^ N := pow_nonneg (sub_nonneg.mpr hs1) N
  linarith

/-- At $s = 1$, the BKA slope achieves the maximum $1 / \ln 2$ for every $N \ge 1$. -/
theorem slopeBka_one {N : ℕ} [NeZero N] : slopeBka N 1 = 1 / Real.log 2 := by
  simp [slopeBka_apply, zero_pow (NeZero.ne N)]

/-- At $s = 1$, the BKU slope achieves the maximum $1 / \ln 2$. -/
theorem slopeBku_one : slopeBku 1 = 1 / Real.log 2 := by simp [slopeBku_apply]

/-- Increasing the number of transmitters $N$ increases the BKA high-SNR slope
(Section VII, `BACKHAUL_BW.tex:1012`). -/
theorem slopeBka_mono_N {M N : ℕ} (hMN : M ≤ N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    slopeBka M s ≤ slopeBka N s := by
  simp only [slopeBka_apply]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hpow : (1 - s) ^ N ≤ (1 - s) ^ M :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hs1) (by linarith) hMN
  linarith

private lemma exp_mul_expIntegralE1_add_gamma_add_log_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x * Real.expIntegralE1 x + Real.eulerMascheroniConstant + Real.log x := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp t * Real.expIntegralE1 t + Real.eulerMascheroniConstant + Real.log t
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (Real.exp t * Real.expIntegralE1 t) t := by
    intro t (ht : 0 < t)
    have h1 := (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_expIntegralE1 ht)
    have h2 := (h1.add_const Real.eulerMascheroniConstant).add (Real.hasDerivAt_log ht.ne')
    convert h2 using 1
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcancel : Real.exp t * (-Real.exp (-t) / t) + t⁻¹ = 0 := by
      rw [mul_div_assoc', mul_neg, hexp_mul, neg_div, one_div, neg_add_cancel]
    linarith
  have hmono : StrictMonoOn f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
    exact mul_pos (Real.exp_pos t) (Real.expIntegralE1_pos ht)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using tendsto_exp_mul_expIntegralE1_add_log (c := 1) zero_lt_one
  have hx2 : x / 2 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (half_pos hx)
  have hlt : f (x / 2) < f x := hmono hx2 (Set.mem_Ioi.mpr hx) (by linarith)
  have hle : 0 ≤ f (x / 2) := by
    have hev : ∀ᶠ t in 𝓝[>] 0, f t ≤ f (x / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with t ht
      exact (hmono (Set.mem_Ioi.mpr ht.1) hx2 ht.2).le
    exact le_of_tendsto hlim hev
  exact lt_of_le_of_lt hle hlt

/-- For $N = 1, K = 1$, the high-SNR power offset of `OTS-BKU` is strictly smaller than that of
`MIN-ES-BKU` for every $\lambda_{\mathrm{E}}^{(1)} > 0$ (Section VII-C, `BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkuK1_lt_offsetMinEsBku_one {lamE1 : ℝ} (hlamE1 : 0 < lamE1) :
    offsetOtsBkuK1 1 lamE1 < offsetMinEsBku 1 ![lamE1] := by
  have hpos := exp_mul_expIntegralE1_add_gamma_add_log_pos hlamE1
  have hots : offsetOtsBkuK1 1 lamE1 = -Real.log lamE1 := by
    simp [offsetOtsBkuK1_apply, harmonicReal_apply, Real.log_inv]
  have hmin : offsetMinEsBku 1 ![lamE1] =
      Real.eulerMascheroniConstant + Real.exp lamE1 * Real.expIntegralE1 lamE1 := by
    have hset : multiIndexSet 1 1 = {fun _ : Fin 1 ↦ 1} := by
      ext i; simp only [mem_multiIndexSet, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun hi ↦ by funext k; fin_cases k; exact hi, fun hi ↦ by simp [hi]⟩
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    have hmult : multiCoeff (fun _ : Fin 1 ↦ 1) = 1 := by simp [multiCoeff_apply]
    simp only [offsetMinEsBku_apply, hset, Finset.sum_singleton, hypoMinWeight_apply,
      tildeLamE_apply, Fin.sum_univ_one, Fin.prod_univ_one, hypoDistinctWeight_apply,
      Matrix.cons_val_zero, hcard, Finset.prod_empty, mul_one, pow_one, hmult, Nat.cast_one,
      one_mul, div_self hlamE1.ne', Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hlamE1]
    ring
  rw [hots, hmin]; linarith

/-- For $N = 1, K = 1$, the high-SNR power offset of `OTS-BKU` is strictly smaller than that of
`TTS-BKU` for every $\lambda_{\mathrm{E}}^{(1)} > 0$ (Section VII-C, `BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkuK1_lt_offsetTtsBku_one {lamE1 : ℝ} (hlamE1 : 0 < lamE1) :
    offsetOtsBkuK1 1 lamE1 < offsetTtsBku 1 ![lamE1] := by
  have hpos := exp_mul_expIntegralE1_add_gamma_add_log_pos hlamE1
  have hots : offsetOtsBkuK1 1 lamE1 = -Real.log lamE1 := by
    simp [offsetOtsBkuK1_apply, harmonicReal_apply, Real.log_inv]
  have htts : offsetTtsBku 1 ![lamE1] =
      Real.eulerMascheroniConstant + Real.exp lamE1 * Real.expIntegralE1 lamE1 := by
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [offsetTtsBku_apply, Finset.Icc_self, Finset.sum_singleton, Fin.sum_univ_one,
      Nat.choose_self, Nat.cast_one, one_mul, hypoDistinctWeight_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, hcard, Finset.prod_empty, mul_one, div_self hlamE1.ne',
      Real.log_one, zero_sub, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hlamE1]
    ring
  rw [hots, htts]; linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate joint witness showing that for $N = 2$, $K = 3$, $s = 4/5$, and
$\lambda_{\mathrm{E}} = (1/4, 1/8, 1/20)$, all four Section VII-A/B asymptotic ESR limits hold
simultaneously together with the strict BKU vs. BKA slope inequality. -/
theorem nonvacuity_asymp_esr_witness :
    let lamE : Fin 3 → ℝ := ![1 / 4, 1 / 8, 1 / 20]
    let B := canonicalBackhaulB 2 3
    let SD := canonicalBackhaulSD 2 3
    let SE := canonicalBackhaulSE 2 3
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 3 (4 / 5) lamD lamE)
        (snrRatioMinEsBku B SD SE) - slopeBku (4 / 5) * (Real.log lamD⁻¹ - offsetMinEsBku 2 lamE))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 3 (4 / 5) lamD lamE)
        (snrRatioMinEsBka B SD SE) -
          slopeBka 2 (4 / 5) * (Real.log lamD⁻¹ - offsetMinEsBka 2 (4 / 5) lamE))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 3 (4 / 5) lamD lamE)
        (snrRatioTtsBku B SD SE) - slopeBku (4 / 5) * (Real.log lamD⁻¹ - offsetTtsBku 2 lamE))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 3 (4 / 5) lamD lamE)
        (snrRatioTtsBka B SD SE) -
          slopeBka 2 (4 / 5) * (Real.log lamD⁻¹ - offsetTtsBka 2 (4 / 5) lamE))
      (𝓝[>] 0) (𝓝 0) ∧
    slopeBku (4 / 5) < slopeBka 2 (4 / 5) := by
  have hs0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hs1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hlamE_pos : ∀ k : Fin 3, 0 < (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hlamE_inj : Function.Injective (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨tendsto_esr_minEsBku_asymp hs0.le hs1.le hlamE_pos hlamE_inj,
    tendsto_esr_minEsBka_asymp hs0 hs1.le hlamE_pos hlamE_inj,
    tendsto_esr_ttsBku_asymp hs0.le hs1.le hlamE_pos hlamE_inj,
    tendsto_esr_ttsBka_asymp hs0 hs1.le hlamE_pos hlamE_inj,
    slopeBku_lt_slopeBka (by norm_num) hs0 hs1⟩

/-- Unconditional non-degenerate joint witness showing that for $N = 2$, $K = 1$, $s = 4/5$, and
$\lambda_{\mathrm{E}}^{(1)} = 1/4$, both Section VII-C high-SNR OTS asymptotic ESR limits hold
simultaneously together with the strict $N = 1$ offset comparison against `MIN-ES-BKU`. -/
theorem nonvacuity_asymp_ots_k1_witness :
    let B := canonicalBackhaulB 2 1
    let SD := canonicalBackhaulSD 2 1
    let SE := canonicalBackhaulSE 2 1
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 1 (4 / 5) lamD ![1 / 4])
        (highSnrOtsBku B SD SE) - slopeBku (4 / 5) * (Real.log lamD⁻¹ - offsetOtsBkuK1 2 (1 / 4)))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lamD : ℝ ↦ esr (canonicalBackhaulMeasure 2 1 (4 / 5) lamD ![1 / 4])
        (highSnrOtsBka B SD SE) -
          slopeBka 2 (4 / 5) * (Real.log lamD⁻¹ - offsetOtsBkaK1 2 (4 / 5) (1 / 4)))
      (𝓝[>] 0) (𝓝 0) ∧
    offsetOtsBkuK1 1 (1 / 4) < offsetMinEsBku 1 ![1 / 4] := by
  have hs0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hs1 : (4 / 5 : ℝ) ≤ 1 := by norm_num
  have hlamE1 : (0 : ℝ) < 1 / 4 := by norm_num
  exact ⟨tendsto_esr_highSnrOtsBku_k1_asymp hs0.le hs1 hlamE1,
    tendsto_esr_highSnrOtsBka_k1_asymp hs0 hs1 hlamE1,
    offsetOtsBkuK1_lt_offsetMinEsBku_one hlamE1⟩

end Papers.arxiv_2212_13931
