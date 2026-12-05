module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Abbasi, Ebrahim Bedeer, "Deep
   Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection",
   arXiv:2204.07569 (v1), https://arxiv.org/abs/2204.07569. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2204_07569.PulseRepresentation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Equivalent FTN Transmission Model, Matched Filter, and BPSK Lattice Observation Model

This module formalizes the continuous-time and discrete-time Faster-than-Nyquist (FTN) system model
in Section II of Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding for
Faster-than-Nyquist (FTN) Signaling Detection"* (`arXiv:2204.07569v1`), under standard Lean axioms.

Substituting the orthonormal-basis pulse expansion $h(t) = \sum_{l \in \mathbb{Z}} h_l
v(t - l\tau T)$ into the FTN transmit signal $s(t) = \sum_n a_n h(t - n\tau T)$ yields the
equivalent orthonormal-basis signal $s(t) = \sum_{n \in \mathbb{Z}} b_n v(t - n\tau T)$ with
discrete convolution coefficients $b_n = \sum_l a_{n-l} h_l$. Passing the AWGN-corrupted received
signal through a filter matched to the real symmetric $\tau T$-orthonormal pulse $v(t)$ whitens the
sampled noise covariance to $\sigma^2 \delta_{m,n}$ and produces the discrete-time observation
$y_n = b_n + w_n$, or in $N$-symbol block matrix form $\bm{y} = \bm{H}\bm{a} + \bm{w}$, over the
$2^N$-element BPSK candidate space $\bm{\mathcal{X}}$.

## Main declarations

* `Papers.arxiv_2204_07569.ftnTransmitSignal`,
  `Papers.arxiv_2204_07569.equivSymbolCoeff`,
  `Papers.arxiv_2204_07569.finiteFtnTransmitSignal`,
  `Papers.arxiv_2204_07569.finiteEquivSymbolCoeff`,
  `Papers.arxiv_2204_07569.extendFinBlock`,
  `Papers.arxiv_2204_07569.ftnTransmitSignal_extendFinBlock`,
  `Papers.arxiv_2204_07569.equivSymbolCoeff_extendFinBlock`,
  `Papers.arxiv_2204_07569.finiteFtnTransmitSignal_eq_tsum_of_shiftOrthonormal`: two-sided and
  finite-block FTN transmit signals, discrete convolution coefficients $b_n$, zero-extension
  bridges, and the orthonormal-basis series expansion directly consuming Lemma 1.
* `Papers.arxiv_2204_07569.matchedFilterOutput`,
  `Papers.arxiv_2204_07569.matchedFilterNoiseSample`,
  `Papers.arxiv_2204_07569.matchedFilter_noise_covariance_eq_kronecker`,
  `Papers.arxiv_2204_07569.matchedFilterOutput_finset_sample_eq_add`,
  `Papers.arxiv_2204_07569.matchedFilterOutput_tsum_sample_eq_add`: matched-filter convolution
  $y(t) = ((s + w) * v)(t)$, Kronecker noise-whitening covariance identity, and sampled observation
  $y_n = b_n + w_n$ for both finite sums and infinite $\ell^1$ series over $\mathbb{Z}$.
* `Papers.arxiv_2204_07569.isiMatrix`,
  `Papers.arxiv_2204_07569.isiMatrix_toeplitz`,
  `Papers.arxiv_2204_07569.receivedVector`,
  `Papers.arxiv_2204_07569.receivedVector_eq_isiMatrix_mulVec_add`: Toeplitz ISI matrix $\bm{H}$
  and vector-matrix observation equation $\bm{y} = \bm{H}\bm{a} + \bm{w}$.
* `Papers.arxiv_2204_07569.bpskMap`,
  `Papers.arxiv_2204_07569.bpskVector`,
  `Papers.arxiv_2204_07569.skewedLatticePoint`,
  `Papers.arxiv_2204_07569.bpskSetPos`,
  `Papers.arxiv_2204_07569.bpskSetNeg`,
  `Papers.arxiv_2204_07569.activeOtherIndices`,
  `Papers.arxiv_2204_07569.card_bpskCandidateSpace`,
  `Papers.arxiv_2204_07569.card_bpskSetPos`,
  `Papers.arxiv_2204_07569.card_bpskSetNeg`: BPSK bit-to-symbol mapping $\{0, 1\} \to \{-1, +1\}$,
  skewed lattice points $\bm{H}\bm{a}(\bm{x})$, half-lattices $\bm{\mathcal{X}}_{k,\pm 1}$ of size
  $2^{N-1}$, and active index set $\mathcal{J}_{k,\bm{x}}$.

## Source correspondence

*  and Fig. 1 (`main.tex`, lines 84–98): `ftnTransmitSignal`,
  `finiteFtnTransmitSignal`, `extendFinBlock`, `ftnTransmitSignal_extendFinBlock`.
*  (`main.tex`, lines 145–155): `equivSymbolCoeff`,
  `finiteEquivSymbolCoeff`, `equivSymbolCoeff_extendFinBlock`,
  `finiteFtnTransmitSignal_eq_tsum_equivBasis`,
  `hasSum_finiteFtnTransmitSignal_of_shiftOrthonormal`,
  `finiteFtnTransmitSignal_eq_tsum_of_shiftOrthonormal`.
*  (`main.tex`, lines 156–165): `matchedFilterOutput`,
  `matchedFilterNoiseSample`, `matchedFilter_noise_covariance_eq_kronecker`,
  `matchedFilterOutput_finset_sample_eq_add`, `matchedFilterOutput_tsum_sample_eq_add`.
*  (`main.tex`, lines 166–171): `isiMatrix`, `isiMatrix_toeplitz`,
  `receivedVector`, `receivedVector_eq_isiMatrix_mulVec_add`,
  `receivedVector_bpsk_eq_skewedLatticePoint_add`.
* Section II BPSK lattice definitions (`main.tex`, lines 180–188): `bpskMap`, `bpskVector`,
  `skewedLatticePoint`, `bpskSetPos`, `bpskSetNeg`, `activeOtherIndices`,
  `card_bpskCandidateSpace`, `card_bpskSetPos`, `card_bpskSetNeg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_07569

open MeasureTheory Matrix Real
open scoped BigOperators ENNReal FourierTransform

/-! ### 1. Equivalent FTN Transmit Signal Using Orthonormal Basis Pulses -/

/-- Two-sided continuous-time FTN transmit signal
$s(t) = \sum_{n \in \mathbb{Z}} a_n h(t - n\tau T)$. -/
def ftnTransmitSignal (τ T : ℝ) (a : ℤ → ℂ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, a n * h (t - (n : ℝ) * (τ * T))

theorem ftnTransmitSignal_def (τ T : ℝ) (a : ℤ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    ftnTransmitSignal τ T a h t = ∑' n : ℤ, a n * h (t - (n : ℝ) * (τ * T)) := by rfl

@[simp, grind =]
theorem ftnTransmitSignal_apply (τ T : ℝ) (a : ℤ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    ftnTransmitSignal τ T a h t = ∑' n : ℤ, a n * h (t - (n : ℝ) * (τ * T)) := by rfl

/-- Discrete convolution coefficient $b_n = \sum_{l \in \mathbb{Z}} a_{n - l} h_l$ of a two-sided
symbol stream `a` with pulse expansion coefficients `h_coeff`. -/
def equivSymbolCoeff (a h_coeff : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' l : ℤ, a (n - l) * h_coeff l

theorem equivSymbolCoeff_def (a h_coeff : ℤ → ℂ) (n : ℤ) :
    equivSymbolCoeff a h_coeff n = ∑' l : ℤ, a (n - l) * h_coeff l := by rfl

@[simp, grind =]
theorem equivSymbolCoeff_apply (a h_coeff : ℤ → ℂ) (n : ℤ) :
    equivSymbolCoeff a h_coeff n = ∑' l : ℤ, a (n - l) * h_coeff l := by rfl

/-- Finite $N$-symbol block FTN transmit signal
$s(t) = \sum_{m \in \mathrm{Fin}\;N} a_m h(t - m\tau T)$. -/
def finiteFtnTransmitSignal {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ m : Fin N, a m * h (t - (m : ℝ) * (τ * T))

theorem finiteFtnTransmitSignal_def {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    finiteFtnTransmitSignal τ T a h t = ∑ m : Fin N, a m * h (t - (m : ℝ) * (τ * T)) := by rfl

@[simp, grind =]
theorem finiteFtnTransmitSignal_apply {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    finiteFtnTransmitSignal τ T a h t = ∑ m : Fin N, a m * h (t - (m : ℝ) * (τ * T)) := by rfl

/-- Finite-block equivalent symbol coefficient $b_n = \sum_{m \in \mathrm{Fin}\;N} a_m h_{n - m}$
obtained by convolving an $N$-symbol block `a` with pulse expansion coefficients `h_coeff`. -/
def finiteEquivSymbolCoeff {N : ℕ} (a : Fin N → ℂ) (h_coeff : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m : Fin N, a m * h_coeff (n - (m : ℤ))

theorem finiteEquivSymbolCoeff_def {N : ℕ} (a : Fin N → ℂ) (h_coeff : ℤ → ℂ) (n : ℤ) :
    finiteEquivSymbolCoeff a h_coeff n = ∑ m : Fin N, a m * h_coeff (n - (m : ℤ)) := by rfl

@[simp, grind =]
theorem finiteEquivSymbolCoeff_apply {N : ℕ} (a : Fin N → ℂ) (h_coeff : ℤ → ℂ) (n : ℤ) :
    finiteEquivSymbolCoeff a h_coeff n = ∑ m : Fin N, a m * h_coeff (n - (m : ℤ)) := by rfl

/-- Zero-extension of an $N$-symbol block `a : Fin N → ℂ` to a two-sided sequence `ℤ → ℂ` supported
on `{0, …, N - 1}`. -/
def extendFinBlock {N : ℕ} (a : Fin N → ℂ) (n : ℤ) : ℂ :=
  if hn : 0 ≤ n ∧ n.toNat < N then a ⟨n.toNat, hn.2⟩ else 0

theorem extendFinBlock_def {N : ℕ} (a : Fin N → ℂ) (n : ℤ) :
    extendFinBlock a n = if hn : 0 ≤ n ∧ n.toNat < N then a ⟨n.toNat, hn.2⟩ else 0 := by rfl

@[simp]
theorem extendFinBlock_coe {N : ℕ} (a : Fin N → ℂ) (m : Fin N) :
    extendFinBlock a (m : ℤ) = a m := by
  have hm : 0 ≤ (m : ℤ) ∧ (m : ℤ).toNat < N := ⟨Int.natCast_nonneg m.1, by simp [m.2]⟩
  simp [extendFinBlock_def, hm]

/-- Evaluating the two-sided `ftnTransmitSignal` on `extendFinBlock a` recovers
`finiteFtnTransmitSignal`. -/
theorem ftnTransmitSignal_extendFinBlock {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    ftnTransmitSignal τ T (extendFinBlock a) h t = finiteFtnTransmitSignal τ T a h t := by
  let emb : Fin N ↪ ℤ := Fin.valEmbedding.trans ⟨Nat.cast, Nat.cast_injective⟩
  rw [ftnTransmitSignal_def, finiteFtnTransmitSignal_def, tsum_eq_sum (s := Finset.univ.map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [emb]
  · intro n hn
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb,
      Function.Embedding.trans_apply, Fin.valEmbedding_apply, Function.Embedding.coeFn_mk] at hn
    have hzero : extendFinBlock a n = 0 := by
      rw [extendFinBlock_def]
      split_ifs with hcond
      · exfalso
        exact hn ⟨n.toNat, hcond.2⟩ (Int.toNat_of_nonneg hcond.1)
      · rfl
    rw [hzero, zero_mul]

/-- Evaluating the two-sided convolution `equivSymbolCoeff` on `extendFinBlock a` recovers
`finiteEquivSymbolCoeff`. -/
theorem equivSymbolCoeff_extendFinBlock {N : ℕ} (a : Fin N → ℂ) (h_coeff : ℤ → ℂ) (n : ℤ) :
    equivSymbolCoeff (extendFinBlock a) h_coeff n = finiteEquivSymbolCoeff a h_coeff n := by
  let emb : Fin N ↪ ℤ := Fin.valEmbedding.trans ⟨Nat.cast, Nat.cast_injective⟩
  rw [equivSymbolCoeff_def, finiteEquivSymbolCoeff_def, ← (Equiv.subLeft n).tsum_eq,
    tsum_eq_sum (s := Finset.univ.map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [emb, Equiv.subLeft_apply]
  · intro k hk
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb,
      Function.Embedding.trans_apply, Fin.valEmbedding_apply, Function.Embedding.coeFn_mk] at hk
    have hzero : extendFinBlock a k = 0 := by
      rw [extendFinBlock_def]
      split_ifs with hcond
      · exfalso
        exact hk ⟨k.toNat, hcond.2⟩ (Int.toNat_of_nonneg hcond.1)
      · rfl
    simp [Equiv.subLeft_apply, hzero]

/-- Substituting a pulse expansion $h(u) = \sum_{l \in \mathbb{Z}} h_l v(u - l\tau T)$ into the
$N$-symbol FTN transmit signal $s(t) = \sum_{m \in \mathrm{Fin}\;N} a_m h(t - m\tau T)$ yields
$\sum_{n \in \mathbb{Z}} b_n v(t - n\tau T)$ with $b_n = \sum_{m \in \mathrm{Fin}\;N} a_m h_{n-m}$.
-/
theorem finiteFtnTransmitSignal_eq_tsum_equivBasis {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ)
    (h v : ℝ → ℂ) (h_coeff : ℤ → ℂ)
    (hh_exp : ∀ u : ℝ, HasSum (fun l : ℤ ↦ h_coeff l * v (u - (l : ℝ) * (τ * T))) (h u))
    (t : ℝ) :
    HasSum
      (fun n : ℤ ↦ finiteEquivSymbolCoeff a h_coeff n * v (t - (n : ℝ) * (τ * T)))
      (finiteFtnTransmitSignal τ T a h t) := by
  have h_shift (m : Fin N) :
      HasSum
        (fun n : ℤ ↦ a m * h_coeff (n - (m : ℤ)) * v (t - (n : ℝ) * (τ * T)))
        (a m * h (t - (m : ℝ) * (τ * T))) := by
    have h1 := (hh_exp (t - (m : ℝ) * (τ * T))).mul_left (a m)
    have h2 := (Equiv.subRight (m : ℤ)).hasSum_iff.mpr h1
    refine h2.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    have htime : t - (m : ℝ) * (τ * T) - ((n - (m : ℤ) : ℤ) : ℝ) * (τ * T) =
        t - (n : ℝ) * (τ * T) := by
      push_cast; ring
    rw [Equiv.subRight_apply, htime, mul_assoc]
  have hsum := hasSum_sum (s := Finset.univ) (f := fun (m : Fin N) (n : ℤ) ↦
    a m * h_coeff (n - (m : ℤ)) * v (t - (n : ℝ) * (τ * T)))
    (fun m _ ↦ h_shift m)
  refine hsum.congr_fun fun n ↦ ?_
  rw [finiteEquivSymbolCoeff_def, Finset.sum_mul]

/-- `tsum` corollary of `finiteFtnTransmitSignal_eq_tsum_equivBasis`. -/
theorem finiteFtnTransmitSignal_eq_tsum {N : ℕ} (τ T : ℝ) (a : Fin N → ℂ)
    (h v : ℝ → ℂ) (h_coeff : ℤ → ℂ)
    (hh_exp : ∀ u : ℝ, HasSum (fun l : ℤ ↦ h_coeff l * v (u - (l : ℝ) * (τ * T))) (h u))
    (t : ℝ) :
    finiteFtnTransmitSignal τ T a h t =
      ∑' n : ℤ, finiteEquivSymbolCoeff a h_coeff n * v (t - (n : ℝ) * (τ * T)) :=
  (finiteFtnTransmitSignal_eq_tsum_equivBasis τ T a h v h_coeff hh_exp t).tsum_eq.symm

/-- **Equivalent orthonormal-basis FTN transmit signal**: for any $T$-shift-orthonormal transmit
pulse $h = \mathcal{F}^{-1} H$ bandlimited to $W < \frac{1}{2\tau T}$ and $\tau T$-shift-orthonormal
basis pulse $v = \mathcal{F}^{-1} V$ satisfying `HasFlatPassbandSpectrum τ T W C₀ V`, the
$N$-symbol FTN transmit signal expands unconditionally as
$\sum_{n \in \mathbb{Z}} b_n v(t - n\tau T)$ with
$b_n = \sum_{m \in \mathrm{Fin}\;N} a_m h_{n - m}$ and $h_l = \frac{\tau T}{C_0} h(l\tau T)$. -/
theorem hasSum_finiteFtnTransmitSignal_of_shiftOrthonormal {N : ℕ} {τ T W : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} (a : Fin N → ℂ)
    {H V h v : ℝ → ℂ} (hh_orth : IsShiftOrthonormal T h) (hH_L2 : MemLp H 2 volume)
    (hH_supp : IsBandLimitedSpectrum W H)
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V) (t : ℝ) :
    HasSum
      (fun n : ℤ ↦
        finiteEquivSymbolCoeff a (pulseSampleCoeff τ T C₀ h) n * v (t - (n : ℝ) * (τ * T)))
      (finiteFtnTransmitSignal τ T a h t) :=
  finiteFtnTransmitSignal_eq_tsum_equivBasis τ T a h v (pulseSampleCoeff τ T C₀ h)
    (hasSum_pulse_of_shiftOrthonormal hτ hT hW hh_orth hH_L2 hH_supp hv_orth hV_L2 hV hh hv) t

/-- `tsum` form of `hasSum_finiteFtnTransmitSignal_of_shiftOrthonormal`. -/
theorem finiteFtnTransmitSignal_eq_tsum_of_shiftOrthonormal {N : ℕ} {τ T W : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} (a : Fin N → ℂ)
    {H V h v : ℝ → ℂ} (hh_orth : IsShiftOrthonormal T h) (hH_L2 : MemLp H 2 volume)
    (hH_supp : IsBandLimitedSpectrum W H)
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V) (t : ℝ) :
    finiteFtnTransmitSignal τ T a h t =
      ∑' n : ℤ,
        finiteEquivSymbolCoeff a (pulseSampleCoeff τ T C₀ h) n * v (t - (n : ℝ) * (τ * T)) :=
  (hasSum_finiteFtnTransmitSignal_of_shiftOrthonormal hτ hT hW a hh_orth hH_L2 hH_supp hv_orth
    hV_L2 hV hh hv t).tsum_eq.symm

/-! ### 2. Matched-Filter Output, Noise Whitening, and Discrete-Time Observation Model -/

/-- Continuous-time matched-filter convolution output
$y(t) = ((s + w) * v)(t) = \int_{\mathbb{R}} (s(u) + w(u))\, v(t - u)\,\mathrm{d}u$. -/
def matchedFilterOutput (s w v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, (s u + w u) * v (t - u)

theorem matchedFilterOutput_def (s w v : ℝ → ℝ) (t : ℝ) :
    matchedFilterOutput s w v t = ∫ u : ℝ, (s u + w u) * v (t - u) := by rfl

@[simp, grind =]
theorem matchedFilterOutput_apply (s w v : ℝ → ℝ) (t : ℝ) :
    matchedFilterOutput s w v t = ∫ u : ℝ, (s u + w u) * v (t - u) := by rfl

/-- Sampled noise component $w_n = (w * v)(n\tau T) = \int_{\mathbb{R}} w(u)\,
v(n\tau T - u)\,\mathrm{d}u$ at the output of the matched filter. -/
def matchedFilterNoiseSample (τ T : ℝ) (w v : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ u : ℝ, w u * v ((n : ℝ) * (τ * T) - u)

theorem matchedFilterNoiseSample_def (τ T : ℝ) (w v : ℝ → ℝ) (n : ℤ) :
    matchedFilterNoiseSample τ T w v n = ∫ u : ℝ, w u * v ((n : ℝ) * (τ * T) - u) := by rfl

@[simp, grind =]
theorem matchedFilterNoiseSample_apply (τ T : ℝ) (w v : ℝ → ℝ) (n : ℤ) :
    matchedFilterNoiseSample τ T w v n = ∫ u : ℝ, w u * v ((n : ℝ) * (τ * T) - u) := by rfl

/-- **Matched-filter noise whitening**: for a real symmetric pulse $v(-t) = v(t)$ whose
complexification satisfies `IsShiftOrthonormal (τ * T)`, the white-noise covariance kernel across
$\tau T$-spaced matched-filter samples equals $\sigma^2 \delta_{m,n}$, eliminating the need for a
discrete-time noise-whitening filter. -/
theorem matchedFilter_noise_covariance_eq_kronecker (τ T σ : ℝ) {v : ℝ → ℝ}
    (hv_symm : ∀ t : ℝ, v (-t) = v t)
    (hv_orth : IsShiftOrthonormal (τ * T) (fun t ↦ (v t : ℂ))) (m n : ℤ) :
    σ ^ 2 * (∫ u : ℝ, v ((m : ℝ) * (τ * T) - u) * v ((n : ℝ) * (τ * T) - u)) =
      if m = n then σ ^ 2 else 0 := by
  have hshift (k : ℤ) (u : ℝ) : v ((k : ℝ) * (τ * T) - u) = v (u - (k : ℝ) * (τ * T)) := by
    have hneg : (k : ℝ) * (τ * T) - u = -(u - (k : ℝ) * (τ * T)) := by ring
    rw [hneg, hv_symm]
  simp_rw [hshift]
  rw [hv_orth.integral_real_mul m n]
  split_ifs <;> ring

private lemma integrable_shift_mul_of_memLp {Δ : ℝ} {v : ℝ → ℝ} (hv_L2 : MemLp v 2 volume)
    (m n : ℤ) :
    Integrable (fun u : ℝ ↦ v (u - (m : ℝ) * Δ) * v (u - (n : ℝ) * Δ)) volume := by
  have hm : MemLp (fun u : ℝ ↦ v (u - (m : ℝ) * Δ)) 2 volume :=
    hv_L2.comp_measurePreserving (measurePreserving_sub_right volume ((m : ℝ) * Δ))
  have hn : MemLp (fun u : ℝ ↦ v (u - (n : ℝ) * Δ)) 2 volume :=
    hv_L2.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * Δ))
  exact hm.integrable_mul hn

/-- Finite-support sampled matched-filter identity: when $s(u) = \sum_{m \in F} b_m v(u - m\tau T)$
for a real, symmetric ($v(-t) = v(t)$), square-integrable, $\tau T$-shift-orthonormal pulse $v$,
sampling $y(t) = ((s + w) * v)(t)$ at $t = n\tau T$ ($n \in F$) yields $y(n\tau T) = b_n + w_n$. -/
theorem matchedFilterOutput_finset_sample_eq_add (τ T : ℝ) (F : Finset ℤ) (b : ℤ → ℝ)
    (w v : ℝ → ℝ) (hv_symm : ∀ t : ℝ, v (-t) = v t) (hv_L2 : MemLp v 2 volume)
    (hv_orth : IsShiftOrthonormal (τ * T) (fun t ↦ (v t : ℂ)))
    (hw_int : ∀ n : ℤ,
      Integrable (fun u : ℝ ↦ w u * v ((n : ℝ) * (τ * T) - u)) volume)
    {n : ℤ} (hn : n ∈ F) :
    matchedFilterOutput (fun u : ℝ ↦ ∑ m ∈ F, b m * v (u - (m : ℝ) * (τ * T))) w v
        ((n : ℝ) * (τ * T)) =
      b n + matchedFilterNoiseSample τ T w v n := by
  rw [matchedFilterOutput_def, matchedFilterNoiseSample_def]
  have hsymm_shift (u : ℝ) :
      v ((n : ℝ) * (τ * T) - u) = v (u - (n : ℝ) * (τ * T)) := by
    have hneg : (n : ℝ) * (τ * T) - u = -(u - (n : ℝ) * (τ * T)) := by ring
    rw [hneg, hv_symm]
  have hv_int (m k : ℤ) := integrable_shift_mul_of_memLp (Δ := τ * T) hv_L2 m k
  have hs_int :
      Integrable
        (fun u : ℝ ↦
          (∑ m ∈ F, b m * v (u - (m : ℝ) * (τ * T))) * v ((n : ℝ) * (τ * T) - u))
        volume := by
    simp_rw [Finset.sum_mul, hsymm_shift, mul_assoc]
    exact integrable_finsetSum F fun m _ ↦ (hv_int m n).const_mul (b m)
  have hsplit :
      (fun u : ℝ ↦
        ((∑ m ∈ F, b m * v (u - (m : ℝ) * (τ * T))) + w u) * v ((n : ℝ) * (τ * T) - u)) =
      fun u : ℝ ↦
        (∑ m ∈ F, b m * v (u - (m : ℝ) * (τ * T))) * v ((n : ℝ) * (τ * T) - u) +
          w u * v ((n : ℝ) * (τ * T) - u) := by
    ext u; ring
  rw [hsplit, integral_add hs_int (hw_int n)]
  congr 1
  simp_rw [Finset.sum_mul, hsymm_shift, mul_assoc]
  rw [integral_finsetSum F fun m _ ↦ (hv_int m n).const_mul (b m)]
  simp_rw [integral_const_mul, hv_orth.integral_real_mul, mul_ite, mul_one, mul_zero]
  simp [hn]

/-- **Infinite-series sampled matched-filter identity**: when $s(u) = \sum_{m \in \mathbb{Z}} b_m
v(u - m\tau T)$ with $\ell^1$-summable coefficients `b : ℤ → ℝ` and a real, symmetric,
square-integrable, $\tau T$-shift-orthonormal pulse $v$, sampling $y(t) = ((s + w) * v)(t)$ at
$t = n\tau T$ yields $y(n\tau T) = b_n + w_n$ for every $n \in \mathbb{Z}$. -/
theorem matchedFilterOutput_tsum_sample_eq_add (τ T : ℝ) {b : ℤ → ℝ} (hb : Summable b)
    (w v : ℝ → ℝ) (hv_symm : ∀ t : ℝ, v (-t) = v t) (hv_L2 : MemLp v 2 volume)
    (hv_orth : IsShiftOrthonormal (τ * T) (fun t ↦ (v t : ℂ)))
    (hw_int : ∀ n : ℤ,
      Integrable (fun u : ℝ ↦ w u * v ((n : ℝ) * (τ * T) - u)) volume)
    (n : ℤ) :
    matchedFilterOutput (fun u : ℝ ↦ ∑' m : ℤ, b m * v (u - (m : ℝ) * (τ * T))) w v
        ((n : ℝ) * (τ * T)) =
      b n + matchedFilterNoiseSample τ T w v n := by
  rw [matchedFilterOutput_def, matchedFilterNoiseSample_def]
  have hsymm_shift (u : ℝ) :
      v ((n : ℝ) * (τ * T) - u) = v (u - (n : ℝ) * (τ * T)) := by
    have hneg : (n : ℝ) * (τ * T) - u = -(u - (n : ℝ) * (τ * T)) := by ring
    rw [hneg, hv_symm]
  let G : ℤ → ℝ → ℝ := fun m u ↦
    b m * (v (u - (m : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T)))
  have hG_int (m : ℤ) : Integrable (G m) volume :=
    (integrable_shift_mul_of_memLp (Δ := τ * T) hv_L2 m n).const_mul (b m)
  have h_prod_norm_le (m : ℤ) :
      (∫ u : ℝ, ‖v (u - (m : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T))‖) ≤ 1 := by
    have hsq_m : Integrable (fun u : ℝ ↦ v (u - (m : ℝ) * (τ * T)) * v (u - (m : ℝ) * (τ * T)))
        volume := integrable_shift_mul_of_memLp (Δ := τ * T) hv_L2 m m
    have hsq_n : Integrable (fun u : ℝ ↦ v (u - (n : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T)))
        volume := integrable_shift_mul_of_memLp (Δ := τ * T) hv_L2 n n
    have hbound :
        (∫ u : ℝ, ‖v (u - (m : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T))‖) ≤
          ∫ u : ℝ,
            (v (u - (m : ℝ) * (τ * T)) * v (u - (m : ℝ) * (τ * T)) +
              v (u - (n : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T))) / 2 := by
      refine integral_mono (integrable_shift_mul_of_memLp (Δ := τ * T) hv_L2 m n).norm
        ((hsq_m.add hsq_n).div_const 2) fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h_amgm : 0 ≤ (|v (u - (m : ℝ) * (τ * T))| - |v (u - (n : ℝ) * (τ * T))|) ^ 2 :=
        sq_nonneg _
      have hm2 : |v (u - (m : ℝ) * (τ * T))| ^ 2 =
          v (u - (m : ℝ) * (τ * T)) * v (u - (m : ℝ) * (τ * T)) := by
        rw [sq_abs, sq]
      have hn2 : |v (u - (n : ℝ) * (τ * T))| ^ 2 =
          v (u - (n : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T)) := by
        rw [sq_abs, sq]
      nlinarith
    have hrhs :
        (∫ u : ℝ,
          (v (u - (m : ℝ) * (τ * T)) * v (u - (m : ℝ) * (τ * T)) +
            v (u - (n : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T))) / 2) = 1 := by
      rw [integral_div, integral_add hsq_m hsq_n, hv_orth.integral_real_mul m m,
        hv_orth.integral_real_mul n n]
      norm_num
    exact hbound.trans_eq hrhs
  have hG_norm_sum : Summable (fun m : ℤ ↦ ∫ u : ℝ, ‖G m u‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hb.norm
    have hconst :
        (∫ u : ℝ, ‖G m u‖) =
          ‖b m‖ * ∫ u : ℝ, ‖v (u - (m : ℝ) * (τ * T)) * v (u - (n : ℝ) * (τ * T))‖ := by
      dsimp only [G]
      simp only [norm_mul]
      exact integral_const_mul ‖b m‖ _
    rw [hconst]
    exact mul_le_of_le_one_right (norm_nonneg _) (h_prod_norm_le m)
  have hs_eq (u : ℝ) :
      (∑' m : ℤ, b m * v (u - (m : ℝ) * (τ * T))) * v ((n : ℝ) * (τ * T) - u) =
        ∑' m : ℤ, G m u := by
    rw [hsymm_shift, ← tsum_mul_right]
    congr 1 with m
    dsimp [G]; ring
  have hs_int : Integrable (fun u : ℝ ↦ ∑' m : ℤ, G m u) volume := by
    refine ⟨AEStronglyMeasurable.tsum fun m ↦ (hG_int m).aestronglyMeasurable, ?_⟩
    have hlint_term (m : ℤ) :
        (∫⁻ u : ℝ, ‖G m u‖ₑ ∂volume) = ENNReal.ofReal (∫ u : ℝ, ‖G m u‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hG_int m).norm (.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun u ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    have hlint_ne_top : (∑' m : ℤ, ∫⁻ u : ℝ, ‖G m u‖ₑ ∂volume) ≠ ⊤ := by
      simp_rw [hlint_term]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hG_norm_sum]
      exact ENNReal.ofReal_ne_top
    calc (∫⁻ u : ℝ, ‖∑' m : ℤ, G m u‖ₑ ∂volume)
        ≤ ∫⁻ u : ℝ, ∑' m : ℤ, ‖G m u‖ₑ ∂volume :=
          lintegral_mono fun u ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' m : ℤ, ∫⁻ u : ℝ, ‖G m u‖ₑ ∂volume :=
          lintegral_tsum fun m ↦ (hG_int m).aestronglyMeasurable.eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hlint_ne_top
  have hsplit :
      (fun u : ℝ ↦
        ((∑' m : ℤ, b m * v (u - (m : ℝ) * (τ * T))) + w u) * v ((n : ℝ) * (τ * T) - u)) =
      fun u : ℝ ↦ (∑' m : ℤ, G m u) + w u * v ((n : ℝ) * (τ * T) - u) := by
    ext u; rw [add_mul, hs_eq]
  rw [hsplit, integral_add hs_int (hw_int n)]
  congr 1
  rw [← (hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum).tsum_eq]
  have h_eval (m : ℤ) : (∫ u : ℝ, G m u) = if m = n then b m else 0 := by
    dsimp [G]
    rw [integral_const_mul, hv_orth.integral_real_mul m n]
    split_ifs <;> ring
  simp_rw [h_eval]
  simp

/-- The $N \times N$ Toeplitz intersymbol-interference (ISI) matrix $\bm{H}$ with entries
$H_{n, m} = h_{n - m}$. -/
def isiMatrix (N : ℕ) (h_coeff : ℤ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m : Fin N ↦ h_coeff ((n : ℤ) - (m : ℤ))

theorem isiMatrix_def (N : ℕ) (h_coeff : ℤ → ℝ) :
    isiMatrix N h_coeff = Matrix.of fun n m : Fin N ↦ h_coeff ((n : ℤ) - (m : ℤ)) := by rfl

@[simp, grind =]
theorem isiMatrix_apply (N : ℕ) (h_coeff : ℤ → ℝ) (n m : Fin N) :
    isiMatrix N h_coeff n m = h_coeff ((n : ℤ) - (m : ℤ)) := by rfl

/-- The $n$-th component of $\bm{H}\bm{a}$ equals the discrete convolution
$b_n = \sum_{m \in \mathrm{Fin}\;N} h_{n - m} a_m$. -/
@[simp, grind =]
theorem isiMatrix_mulVec_apply {N : ℕ} (h_coeff : ℤ → ℝ) (a : Fin N → ℝ) (n : Fin N) :
    (isiMatrix N h_coeff *ᵥ a) n = ∑ m : Fin N, h_coeff ((n : ℤ) - (m : ℤ)) * a m := by
  simp [mulVec, dotProduct]

/-- Toeplitz invariance of `isiMatrix`: entry `(n, m)` depends only on the integer lag
`(n : ℤ) - m`. -/
theorem isiMatrix_toeplitz {N : ℕ} (h_coeff : ℤ → ℝ) {n₁ m₁ n₂ m₂ : Fin N}
    (h : (n₁ : ℤ) - (m₁ : ℤ) = (n₂ : ℤ) - (m₂ : ℤ)) :
    isiMatrix N h_coeff n₁ m₁ = isiMatrix N h_coeff n₂ m₂ := by
  simp only [isiMatrix_apply, h]

/-- Received sampled FTN vector $\bm{y} \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;N)$
with components $y_n = b_n + w_n$, where $b_n = \sum_{m \in \mathrm{Fin}\;N} a_m h_{n - m}$. -/
def receivedVector {N : ℕ} (h_coeff : ℤ → ℝ) (a w : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ (∑ m : Fin N, a m * h_coeff ((n : ℤ) - (m : ℤ))) + w n

theorem receivedVector_def {N : ℕ} (h_coeff : ℤ → ℝ) (a w : Fin N → ℝ) :
    receivedVector h_coeff a w =
      WithLp.toLp 2 fun n : Fin N ↦ (∑ m : Fin N, a m * h_coeff ((n : ℤ) - (m : ℤ))) + w n := by rfl

@[simp, grind =]
theorem receivedVector_apply {N : ℕ} (h_coeff : ℤ → ℝ) (a w : Fin N → ℝ) (n : Fin N) :
    (receivedVector h_coeff a w).ofLp n =
      (∑ m : Fin N, a m * h_coeff ((n : ℤ) - (m : ℤ))) + w n := by rfl

/-- Matrix-vector decomposition $\bm{y} = \bm{H}\bm{a} + \bm{w}$ of the sampled received FTN
vector. -/
theorem receivedVector_eq_isiMatrix_mulVec_add {N : ℕ} (h_coeff : ℤ → ℝ) (a w : Fin N → ℝ) :
    receivedVector h_coeff a w =
      WithLp.toLp 2 (isiMatrix N h_coeff *ᵥ a) + WithLp.toLp 2 w := by
  ext n
  simp only [receivedVector_apply, WithLp.ofLp_add, Pi.add_apply, isiMatrix_mulVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm (a m) _

/-! ### 3. BPSK Bit-to-Symbol Mapping and Skewed Lattice Candidate Partitions -/

/-- Binary phase-shift keying (BPSK) bit-to-symbol mapping $\mathrm{map} : \mathrm{Bool} \to
\mathbb{R}$ sending bit `false` ($0$) to $-1$ and bit `true` ($1$) to $+1$. -/
def bpskMap (b : Bool) : ℝ :=
  if b then 1 else -1

theorem bpskMap_def (b : Bool) : bpskMap b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem bpskMap_true : bpskMap true = 1 := by rfl

@[simp, grind =]
theorem bpskMap_false : bpskMap false = -1 := by rfl

@[simp]
theorem bpskMap_eq_one_iff {b : Bool} : bpskMap b = 1 ↔ b = true := by
  cases b <;> norm_num [bpskMap]

@[simp]
theorem bpskMap_eq_neg_one_iff {b : Bool} : bpskMap b = -1 ↔ b = false := by
  cases b <;> norm_num [bpskMap]

@[simp]
theorem bpskMap_sq (b : Bool) : bpskMap b ^ 2 = 1 := by
  cases b <;> norm_num [bpskMap]

@[simp]
theorem abs_bpskMap (b : Bool) : |bpskMap b| = 1 := by
  cases b <;> norm_num [bpskMap]

theorem bpskMap_injective : Function.Injective bpskMap := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> first | rfl | norm_num [bpskMap] at h

/-- Euclidean BPSK symbol vector $\bm{a}(\bm{x}) \in \mathrm{EuclideanSpace}\;\mathbb{R}\;
(\mathrm{Fin}\;N)$ associated with a bit vector $\bm{x} \in \{0, 1\}^N$. -/
def bpskVector {N : ℕ} (x : Fin N → Bool) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦ bpskMap (x k)

theorem bpskVector_def {N : ℕ} (x : Fin N → Bool) :
    bpskVector x = WithLp.toLp 2 fun k : Fin N ↦ bpskMap (x k) := by rfl

@[simp, grind =]
theorem bpskVector_apply {N : ℕ} (x : Fin N → Bool) (k : Fin N) :
    (bpskVector x).ofLp k = bpskMap (x k) := by rfl

/-- Skewed lattice point $\bm{H}\bm{a}(\bm{x}) \in \mathrm{EuclideanSpace}\;\mathbb{R}\;
(\mathrm{Fin}\;N)$ generated by an ISI matrix $\bm{H}$ and BPSK bit block $\bm{x}$. -/
def skewedLatticePoint {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Bool) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (H *ᵥ fun k : Fin N ↦ bpskMap (x k))

theorem skewedLatticePoint_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Bool) :
    skewedLatticePoint H x = WithLp.toLp 2 (H *ᵥ fun k : Fin N ↦ bpskMap (x k)) := by rfl

@[simp, grind =]
theorem skewedLatticePoint_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Bool)
    (k : Fin N) :
    (skewedLatticePoint H x).ofLp k = (H *ᵥ fun j : Fin N ↦ bpskMap (x j)) k := by rfl

/-- For BPSK data symbols `a k = bpskMap (x k)`, the received vector decomposes as
`skewedLatticePoint (isiMatrix N h_coeff) x + w`. -/
theorem receivedVector_bpsk_eq_skewedLatticePoint_add {N : ℕ} (h_coeff : ℤ → ℝ)
    (x : Fin N → Bool) (w : Fin N → ℝ) :
    receivedVector h_coeff (fun k ↦ bpskMap (x k)) w =
      skewedLatticePoint (isiMatrix N h_coeff) x + WithLp.toLp 2 w :=
  receivedVector_eq_isiMatrix_mulVec_add h_coeff (fun k ↦ bpskMap (x k)) w

/-- The candidate set $\bm{\mathcal{X}} = (\mathrm{Fin}\;N \to \mathrm{Bool})$ of all BPSK
transmit blocks has cardinality $2^N$. -/
theorem card_bpskCandidateSpace (N : ℕ) :
    Fintype.card (Fin N → Bool) = 2 ^ N := by
  simp

/-- Positive half-lattice $\bm{\mathcal{X}}_{k,+1} = \{\bm{x} \in \bm{\mathcal{X}} \mid
\mathrm{map}(x_k) = +1\}$ for bit position $k \in \mathrm{Fin}\;N$. -/
def bpskSetPos {N : ℕ} (k : Fin N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x ↦ x k = true

theorem bpskSetPos_def {N : ℕ} (k : Fin N) :
    bpskSetPos k = Finset.univ.filter fun x ↦ x k = true := by rfl

@[simp, grind =]
theorem mem_bpskSetPos_iff {N : ℕ} {k : Fin N} {x : Fin N → Bool} :
    x ∈ bpskSetPos k ↔ x k = true := by
  simp [bpskSetPos]

theorem mem_bpskSetPos_iff_bpskMap {N : ℕ} {k : Fin N} {x : Fin N → Bool} :
    x ∈ bpskSetPos k ↔ bpskMap (x k) = 1 := by
  simp

/-- Negative half-lattice $\bm{\mathcal{X}}_{k,-1} = \{\bm{x} \in \bm{\mathcal{X}} \mid
\mathrm{map}(x_k) = -1\}$ for bit position $k \in \mathrm{Fin}\;N$. -/
def bpskSetNeg {N : ℕ} (k : Fin N) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x ↦ x k = false

theorem bpskSetNeg_def {N : ℕ} (k : Fin N) :
    bpskSetNeg k = Finset.univ.filter fun x ↦ x k = false := by rfl

@[simp, grind =]
theorem mem_bpskSetNeg_iff {N : ℕ} {k : Fin N} {x : Fin N → Bool} :
    x ∈ bpskSetNeg k ↔ x k = false := by
  simp [bpskSetNeg]

theorem mem_bpskSetNeg_iff_bpskMap {N : ℕ} {k : Fin N} {x : Fin N → Bool} :
    x ∈ bpskSetNeg k ↔ bpskMap (x k) = -1 := by
  simp

/-- $\bm{\mathcal{X}}_{k,+1}$ and $\bm{\mathcal{X}}_{k,-1}$ are disjoint and partition
$\bm{\mathcal{X}}$. -/
theorem bpskSetPos_disjoint_bpskSetNeg {N : ℕ} (k : Fin N) :
    Disjoint (bpskSetPos k) (bpskSetNeg k) := by
  rw [bpskSetPos_def, bpskSetNeg_def, Finset.disjoint_filter]
  intro x _ h1 h2
  rw [h1] at h2
  cases h2

@[simp]
theorem bpskSetPos_union_bpskSetNeg {N : ℕ} (k : Fin N) :
    bpskSetPos k ∪ bpskSetNeg k = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_bpskSetPos_iff, mem_bpskSetNeg_iff, Finset.mem_univ, iff_true]
  cases x k <;> simp

/-- Bit-flip involution on position $k$, swapping $\bm{\mathcal{X}}_{k,+1}$ and
$\bm{\mathcal{X}}_{k,-1}$. -/
def flipBitAt {N : ℕ} (k : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun x := Function.update x k (!x k)
  invFun x := Function.update x k (!x k)
  left_inv x := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  right_inv x := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]

@[simp]
theorem flipBitAt_apply {N : ℕ} (k : Fin N) (x : Fin N → Bool) :
    flipBitAt k x = Function.update x k (!x k) := by rfl

@[simp]
theorem flipBitAt_symm {N : ℕ} (k : Fin N) :
    (flipBitAt k).symm = flipBitAt k := by rfl

@[simp]
theorem card_bpskSetPos {N : ℕ} (k : Fin N) :
    (bpskSetPos k).card = 2 ^ (N - 1) := by
  have hbij : (bpskSetPos k).card = (bpskSetNeg k).card := by
    refine Finset.card_bij (fun x _ ↦ flipBitAt k x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
      (fun y hy ↦ ⟨flipBitAt k y, ?_, (flipBitAt k).apply_symm_apply y⟩)
    · rw [mem_bpskSetPos_iff] at hx
      simp [hx]
    · exact (flipBitAt k).injective h
    · rw [mem_bpskSetNeg_iff] at hy
      simp [hy]
  have hunion := Finset.card_union_of_disjoint (bpskSetPos_disjoint_bpskSetNeg k)
  rw [bpskSetPos_union_bpskSetNeg, Finset.card_univ, card_bpskCandidateSpace, ← hbij] at hunion
  have hN : 1 ≤ N := Fin.pos k
  have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_two]
  omega

@[simp]
theorem card_bpskSetNeg {N : ℕ} (k : Fin N) :
    (bpskSetNeg k).card = 2 ^ (N - 1) := by
  have hunion := Finset.card_union_of_disjoint (bpskSetPos_disjoint_bpskSetNeg k)
  rw [bpskSetPos_union_bpskSetNeg, Finset.card_univ, card_bpskCandidateSpace,
    card_bpskSetPos] at hunion
  have hN : 1 ≤ N := Fin.pos k
  have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_two]
  omega

theorem bpskSetPos_nonempty {N : ℕ} (k : Fin N) : (bpskSetPos k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := card_bpskSetPos k
  rw [hemp, Finset.card_empty] at hcard
  exact (Nat.pow_pos (by decide : 0 < 2)).ne hcard

theorem bpskSetNeg_nonempty {N : ℕ} (k : Fin N) : (bpskSetNeg k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := card_bpskSetNeg k
  rw [hemp, Finset.card_empty] at hcard
  exact (Nat.pow_pos (by decide : 0 < 2)).ne hcard

/-- Active other-bit index set $\mathcal{J}_{k,\bm{x}} = \{j \in \mathrm{Fin}\;N \mid
j \ne k \wedge \mathrm{map}(x_j) = +1\}$. -/
def activeOtherIndices {N : ℕ} (k : Fin N) (x : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ j ≠ k ∧ x j = true

theorem activeOtherIndices_def {N : ℕ} (k : Fin N) (x : Fin N → Bool) :
    activeOtherIndices k x = Finset.univ.filter fun j ↦ j ≠ k ∧ x j = true := by rfl

@[simp, grind =]
theorem mem_activeOtherIndices_iff {N : ℕ} {k : Fin N} {x : Fin N → Bool} {j : Fin N} :
    j ∈ activeOtherIndices k x ↔ j ≠ k ∧ x j = true := by
  simp [activeOtherIndices]

theorem notMem_activeOtherIndices_self {N : ℕ} (k : Fin N) (x : Fin N → Bool) :
    k ∉ activeOtherIndices k x := by
  simp

end Papers.arxiv_2204_07569
