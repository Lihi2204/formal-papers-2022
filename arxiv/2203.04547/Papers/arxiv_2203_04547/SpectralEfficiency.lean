module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.ZFWishart
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Downlink Spectral Efficiency, UatF SINR Decomposition, and Exact Finite-Antenna MRT SINR

Formalization of `JUAM.tex` Section IV (Eqs. (17)--(21)) and exact finite-`(N, L)` UatF
moment evaluation:

* Generic UatF SINR definitions (`\label{sinrun}` Eq. (18), `\label{sinrmu}` Eq. (19)),
  scheme-indexed Eq. (8) precoder SINRs, literal Eq. (12)/(14) SINRs, and Eq. (17) spectral
  efficiency.
* Theorem 1 claimed closed-form SINR expressions (`\label{closeun}` Eq. (20), `\label{closemu}`
  Eq. (21)).
* Exact UatF variance decomposition `𝔼[‖Z - 𝔼[Z]‖²] = 𝔼[‖Z‖²] - ‖𝔼[Z]‖²`, denominator
  positivity, and general Cauchy--Schwarz SINR upper bounds.
* Exact fourth-moment and weighted quadratic-form expectations for diagonal proper complex
  Gaussians, plus independent cross-channel quadratic moments.
* Exact finite-`(N, L)` closed-form UatF SINR formulas for MRT unicast and multicast transmission,
  correcting both the missing `L` factor in the denominator of Eqs. (20)--(21) and the RAU-sum
  inhomogeneity discrepancy in `ζ_{m,k}`.

## Source correspondence

* `JUAM.tex` Section IV (`\label{sinr}`, Theorem 1) and Appendix A (lines 1431--1729).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. UatF SINR, Spectral Efficiency (Eqs. (17)--(19)), and Claimed Theorem 1 -/

/-- Generic UatF unicast SINR functional for arbitrary precoder families `(v, w)`
(`JUAM.tex` Eq. (18)). -/
@[expose] noncomputable def uatfUnicastSINR {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U) : ℝ :=
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let sig := ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ v k ω ∂μ‖ ^ 2
  let den := sigmaDlSq - sig +
    (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2 ∂μ) +
    (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ w r ω‖ ^ 2 ∂μ)
  sig / den

lemma uatfUnicastSINR_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U) :
    uatfUnicastSINR beta sigmaUlSq sigmaDlSq v w k =
      ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ v k ω
          ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 /
        (sigmaDlSq -
          ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ v k ω
            ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 +
          (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq) +
          (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ w r ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq)) := rfl

/-- Generic UatF multicast SINR functional for arbitrary precoder families `(v, w)`
(`JUAM.tex` Eq. (19)). -/
@[expose] noncomputable def uatfMulticastSINR {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (m : Fin M) (k : Fin (K m)) : ℝ :=
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let sig := ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ w m ω ∂μ‖ ^ 2
  let den := sigmaDlSq - sig +
    (∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ v u ω‖ ^ 2 ∂μ) +
    (∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w r ω‖ ^ 2 ∂μ)
  sig / den

lemma uatfMulticastSINR_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (m : Fin M) (k : Fin (K m)) :
    uatfMulticastSINR eta sigmaUlSq sigmaDlSq v w m k =
      ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ w m ω
          ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 /
        (sigmaDlSq -
          ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ w m ω
            ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 +
          (∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ v u ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq) +
          (∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w r ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq)) := rfl

/-- Eq. (8)-normalized unicast UatF SINR `SINR_{k,un}^{pre}`
(`JUAM.tex` Eq. (18)). -/
@[expose] noncomputable def unicastSINR (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl pDl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) : ℝ :=
  uatfUnicastSINR beta sigmaUlSq sigmaDlSq
    (unicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k

lemma unicastSINR_def (scheme : PrecodingScheme) {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) :
    unicastSINR scheme (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      uatfUnicastSINR beta sigmaUlSq sigmaDlSq
        (unicastPrecode scheme (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecode scheme (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k := rfl

/-- Eq. (8)-normalized multicast UatF SINR `SINR_{m,k,mu}^{pre}`
(`JUAM.tex` Eq. (19)). -/
@[expose] noncomputable def multicastSINR (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl pDl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  uatfMulticastSINR eta sigmaUlSq sigmaDlSq
    (unicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k

lemma multicastSINR_def (scheme : PrecodingScheme) {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) :
    multicastSINR scheme (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      uatfMulticastSINR eta sigmaUlSq sigmaDlSq
        (unicastPrecode scheme (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecode scheme (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k := rfl

/-- Unicast UatF SINR using the literal Eq. (12) ZF precoders. -/
@[expose] noncomputable def unicastSINRZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) : ℝ :=
  uatfUnicastSINR beta sigmaUlSq sigmaDlSq
    (unicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k

lemma unicastSINRZFLit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) :
    unicastSINRZFLit (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      uatfUnicastSINR beta sigmaUlSq sigmaDlSq
        (unicastPrecodeZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecodeZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k := rfl

/-- Multicast UatF SINR using the literal Eq. (12) ZF precoders. -/
@[expose] noncomputable def multicastSINRZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) : ℝ :=
  uatfMulticastSINR eta sigmaUlSq sigmaDlSq
    (unicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k

lemma multicastSINRZFLit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) :
    multicastSINRZFLit (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      uatfMulticastSINR eta sigmaUlSq sigmaDlSq
        (unicastPrecodeZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecodeZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k := rfl

/-- Unicast UatF SINR using the literal Eq. (14) MMSE precoders. -/
@[expose] noncomputable def unicastSINRMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) : ℝ :=
  uatfUnicastSINR beta sigmaUlSq sigmaDlSq
    (unicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k

lemma unicastSINRMMSELit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) :
    unicastSINRMMSELit (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      uatfUnicastSINR beta sigmaUlSq sigmaDlSq
        (unicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) k := rfl

/-- Multicast UatF SINR using the literal Eq. (14) MMSE precoders. -/
@[expose] noncomputable def multicastSINRMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) : ℝ :=
  uatfMulticastSINR eta sigmaUlSq sigmaDlSq
    (unicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
    (multicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k

lemma multicastSINRMMSELit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) :
    multicastSINRMMSELit (L := L) beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      uatfMulticastSINR eta sigmaUlSq sigmaDlSq
        (unicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi)
        (multicastPrecodeMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi) m k := rfl

/-- Achievable downlink spectral efficiency `(1 - τ / T) log₂ (1 + SINR)`
(`JUAM.tex` Eq. (17)). -/
@[expose] noncomputable def spectralEfficiency (tau T : ℕ) (sinr : ℝ) : ℝ :=
  (1 - (tau : ℝ) / (T : ℝ)) * Real.logb 2 (1 + sinr)

lemma spectralEfficiency_def (tau T : ℕ) (sinr : ℝ) :
    spectralEfficiency tau T sinr = (1 - (tau : ℝ) / (T : ℝ)) * Real.logb 2 (1 + sinr) := rfl

/-- Unicast spectral efficiency `SE_{k,un}^{pre}` (`JUAM.tex` Eq. (17)). -/
@[expose] noncomputable def unicastSE (scheme : PrecodingScheme) {N L U M tau : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) : ℝ :=
  spectralEfficiency tau T
    (unicastSINR scheme (N := N) (L := L) (U := U) (M := M) (K := K)
      beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k)

lemma unicastSE_def (scheme : PrecodingScheme) {N L U M tau : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U) :
    unicastSE scheme (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      spectralEfficiency tau T
        (unicastSINR scheme (N := N) (L := L) (U := U) (M := M) (K := K)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k) := rfl

/-- Multicast spectral efficiency `SE_{m,k,mu}^{pre}` (`JUAM.tex` Eq. (17)). -/
@[expose] noncomputable def multicastSE (scheme : PrecodingScheme) {N L U M tau : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) : ℝ :=
  spectralEfficiency tau T
    (multicastSINR scheme (N := N) (L := L) (U := U) (M := M) (K := K)
      beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k)

lemma multicastSE_def (scheme : PrecodingScheme) {N L U M tau : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) :
    multicastSE scheme (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      spectralEfficiency tau T
        (multicastSINR scheme (N := N) (L := L) (U := U) (M := M) (K := K)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k) := rfl

/-- Scalar array-gain factor `J` claimed in Theorem 1 (`JUAM.tex:815-823`). -/
@[expose] noncomputable def claimedFactorJ (scheme : PrecodingScheme) (N L U M : ℕ) : ℝ :=
  match scheme with
  | .mrt => (L : ℝ)
  | .zf => ((N * L - M - U : ℕ) : ℝ)
  | .mmse => ((N * L : ℝ) ^ 2) / ((N * L - M - U : ℕ) : ℝ)

@[simp]
lemma claimedFactorJ_mrt (N L U M : ℕ) : claimedFactorJ .mrt N L U M = (L : ℝ) := rfl

@[simp]
lemma claimedFactorJ_zf (N L U M : ℕ) :
    claimedFactorJ .zf N L U M = ((N * L - M - U : ℕ) : ℝ) := rfl

@[simp]
lemma claimedFactorJ_mmse (N L U M : ℕ) :
    claimedFactorJ .mmse N L U M = ((N * L : ℝ) ^ 2) / ((N * L - M - U : ℕ) : ℝ) := rfl

/-- Closed-form unicast SINR expression claimed in Theorem 1 Eq. (20)
(`JUAM.tex:786-792`). -/
@[expose] noncomputable def claimedUnicastSINR (scheme : PrecodingScheme) {N L U M : ℕ}
    (tau : ℕ) (beta : Fin N → Fin U → ℝ) (pUl pDl : Fin U → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (k : Fin U) : ℝ :=
  let J := claimedFactorJ scheme N L U M
  let βsum : ℝ := ∑ n : Fin N, beta n k
  (J * pDl k * thetaSum tau pUl sigmaUlSq beta k) /
    (sigmaDlSq +
      (∑ u : Fin U, (1 / ((N : ℝ) * L)) * pDl u * βsum) +
      (∑ r : Fin M, (1 / ((N : ℝ) * L)) * qDl r * βsum))

lemma claimedUnicastSINR_def (scheme : PrecodingScheme) {N L U M : ℕ} (tau : ℕ)
    (beta : Fin N → Fin U → ℝ) (pUl pDl : Fin U → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (k : Fin U) :
    claimedUnicastSINR scheme (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k =
      (claimedFactorJ scheme N L U M * pDl k * thetaSum tau pUl sigmaUlSq beta k) /
        (sigmaDlSq +
          (∑ u : Fin U, (1 / ((N : ℝ) * L)) * pDl u * ∑ n : Fin N, beta n k) +
          (∑ r : Fin M, (1 / ((N : ℝ) * L)) * qDl r * ∑ n : Fin N, beta n k)) := rfl

/-- Closed-form multicast SINR expression claimed in Theorem 1 Eq. (21)
(`JUAM.tex:794-800`). -/
@[expose] noncomputable def claimedMulticastSINR (scheme : PrecodingScheme) {N L U M : ℕ}
    (tau : ℕ) {K : Fin M → ℕ} (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  let J := claimedFactorJ scheme N L U M
  let ηsum : ℝ := ∑ n : Fin N, eta m k n
  (J * qDl m * zetaSum tau qUl sigmaUlSq eta m k) /
    (sigmaDlSq +
      (∑ u : Fin U, (1 / ((N : ℝ) * L)) * pDl u * ηsum) +
      (∑ r : Fin M, (1 / ((N : ℝ) * L)) * qDl r * ηsum))

lemma claimedMulticastSINR_def (scheme : PrecodingScheme) {N L U M : ℕ} (tau : ℕ)
    {K : Fin M → ℕ} (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pDl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (m : Fin M) (k : Fin (K m)) :
    claimedMulticastSINR scheme (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k =
      (claimedFactorJ scheme N L U M * qDl m * zetaSum tau qUl sigmaUlSq eta m k) /
        (sigmaDlSq +
          (∑ u : Fin U, (1 / ((N : ℝ) * L)) * pDl u * ∑ n : Fin N, eta m k n) +
          (∑ r : Fin M, (1 / ((N : ℝ) * L)) * qDl r * ∑ n : Fin N, eta m k n)) := rfl

/-! ### 2. UatF Variance Decomposition, Nonnegativity, and Cauchy--Schwarz Bounds -/

/-- Exact complex second-moment variance identity:
`𝔼[‖Z - 𝔼[Z]‖²] = 𝔼[‖Z‖²] - ‖𝔼[Z]‖²` for any `Z : Ω → ℂ` with `Integrable (‖Z ·‖ ^ 2)`. -/
theorem integral_norm_sub_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZ1 : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖∫ ω, Z ω ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  have hpt : (fun ω ↦ ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2) =
      fun ω ↦ ‖Z ω‖ ^ 2 + ‖m‖ ^ 2 - 2 * (Z ω * star m).re := by
    funext ω
    change ‖Z ω - m‖ ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq, sub_eq_add_neg, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_neg, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    ring
  have hadd_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 + ‖m‖ ^ 2) μ :=
    hZ2.add (integrable_const _)
  have hmul_int : Integrable (fun ω ↦ 2 * (Z ω * star m).re) μ :=
    ((hZ1.mul_const (star m)).re).const_mul 2
  have hre : ∫ ω, (Z ω * star m).re ∂μ = ‖m‖ ^ 2 := by
    have hc : ∫ ω, (Z ω * star m).re ∂μ = (∫ ω, Z ω * star m ∂μ).re := by
      simpa only [RCLike.re_eq_complex_re] using integral_re (hZ1.mul_const (star m))
    rw [hc, integral_mul_const]
    change (m * star m).re = ‖m‖ ^ 2
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hpt, integral_sub hadd_int hmul_int, integral_add hZ2 (integrable_const _),
    integral_const, integral_const_mul, hre, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  ring

theorem norm_integral_sq_le_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZ1 : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) :
    ‖∫ ω, Z ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  have h := integral_norm_sub_integral_sq hZ1 hZ2
  have hnn : 0 ≤ ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma real_cauchy_schwarz_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  let a := ∫ ω, f ω ^ 2 ∂μ
  let b := ∫ ω, f ω * g ω ∂μ
  let c := ∫ ω, g ω ^ 2 ∂μ
  have ha0 : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hc0 : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := fun t ↦ by
    have hpt : (fun ω ↦ (t * f ω - g ω) ^ 2) =
        fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 :=
      funext fun _ ↦ by ring
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) μ := hf2.const_mul _
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) μ := hfg.const_mul _
    have hsub : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) μ := h1.sub h2
    have hint : Integrable (fun ω ↦ (t * f ω - g ω) ^ 2) μ := by
      rw [hpt]; exact hsub.add hg2
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hpt, integral_add hsub hg2, integral_sub h1 h2, integral_const_mul,
      integral_const_mul] at hnn
    exact hnn
  by_cases ha : a = 0
  · have hq := fun t : ℝ ↦ hquad t
    simp only [ha, mul_zero] at hq
    by_contra hb
    have hneg : b ^ 2 > a * c := by nlinarith
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0] at hneg
      simp [ha] at hneg
    have hcontra := hq ((c + 1) / (2 * b))
    have hmul : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hb0]
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hq := hquad (b / a)
    have hsimp : (b / a) ^ 2 * a - 2 * (b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']
      ring
    rw [hsimp, le_div_iff₀' ha_pos, mul_zero] at hq
    linarith

/-- Integral Cauchy--Schwarz bound `‖𝔼[xᴴ y]‖² ≤ 𝔼[‖x‖₂²] * 𝔼[‖y‖₂²]` requiring only first-moment
integrability of `sqNorm₂ ∘ x` and `sqNorm₂ ∘ y`. -/
theorem norm_integral_dotProduct_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {x y : Ω → Fin d → ℂ} (hx_meas : AEMeasurable x μ) (hy_meas : AEMeasurable y μ)
    (hx : Integrable (fun ω ↦ sqNorm₂ (x ω)) μ) (hy : Integrable (fun ω ↦ sqNorm₂ (y ω)) μ) :
    ‖∫ ω, star (x ω) ⬝ᵥ y ω ∂μ‖ ^ 2 ≤
      (∫ ω, sqNorm₂ (x ω) ∂μ) * (∫ ω, sqNorm₂ (y ω) ∂μ) := by
  have hdot_meas : AEStronglyMeasurable (fun ω ↦ star (x ω) ⬝ᵥ y ω) μ := by
    have hmeas : Measurable (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ star p.1 ⬝ᵥ p.2) := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact ((Continuous.measurable
          (continuous_star.comp (continuous_apply (A := fun _ : Fin d ↦ ℂ) i))).comp
        measurable_fst).mul
        ((Continuous.measurable (continuous_apply (A := fun _ : Fin d ↦ ℂ) i)).comp
          measurable_snd)
    exact (hmeas.aemeasurable.comp_aemeasurable (hx_meas.prodMk hy_meas)).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (sqNorm₂ (x ω))) μ :=
    (Real.continuous_sqrt.comp continuous_sqNorm₂).aestronglyMeasurable.comp_aemeasurable hx_meas
  have hg_meas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (sqNorm₂ (y ω))) μ :=
    (Real.continuous_sqrt.comp continuous_sqNorm₂).aestronglyMeasurable.comp_aemeasurable hy_meas
  have hbound : ∀ ω, ‖star (x ω) ⬝ᵥ y ω‖ ≤
      Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω)) := fun ω ↦ by
    have hsq := norm_dotProduct_sq_le_sqNorm₂ (x ω) (y ω)
    rw [← Real.mul_self_sqrt (sqNorm₂_nonneg (x ω)),
      ← Real.mul_self_sqrt (sqNorm₂_nonneg (y ω))] at hsq
    have hr : (Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω))) ^ 2 =
        (Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (x ω))) *
          (Real.sqrt (sqNorm₂ (y ω)) * Real.sqrt (sqNorm₂ (y ω))) := by ring
    rw [← hr] at hsq
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hprod_int :
      Integrable (fun ω ↦ Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω))) μ := by
    refine Integrable.mono' ((hx.add hy).div_const 2) (hf_meas.mul hg_meas)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [Pi.div_apply, Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (sqNorm₂ (x ω)) - Real.sqrt (sqNorm₂ (y ω))),
      Real.sq_sqrt (sqNorm₂_nonneg (x ω)), Real.sq_sqrt (sqNorm₂_nonneg (y ω))]
  have hdot_int : Integrable (fun ω ↦ ‖star (x ω) ⬝ᵥ y ω‖) μ :=
    hprod_int.mono' hdot_meas.norm (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound ω)
  have h1 : ‖∫ ω, star (x ω) ⬝ᵥ y ω ∂μ‖ ≤ ∫ ω, ‖star (x ω) ⬝ᵥ y ω‖ ∂μ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ ω, ‖star (x ω) ⬝ᵥ y ω‖ ∂μ ≤
      ∫ ω, Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω)) ∂μ :=
    integral_mono hdot_int hprod_int hbound
  have hcs := real_cauchy_schwarz_integral
    (by simpa [Real.sq_sqrt (sqNorm₂_nonneg _)] using hx)
    (by simpa [Real.sq_sqrt (sqNorm₂_nonneg _)] using hy) hprod_int
  have hx_sq : (fun ω ↦ Real.sqrt (sqNorm₂ (x ω)) ^ 2) = fun ω ↦ sqNorm₂ (x ω) :=
    funext fun ω ↦ Real.sq_sqrt (sqNorm₂_nonneg _)
  have hy_sq : (fun ω ↦ Real.sqrt (sqNorm₂ (y ω)) ^ 2) = fun ω ↦ sqNorm₂ (y ω) :=
    funext fun ω ↦ Real.sq_sqrt (sqNorm₂_nonneg _)
  rw [hx_sq, hy_sq] at hcs
  have hle : ‖∫ ω, star (x ω) ⬝ᵥ y ω ∂μ‖ ≤
      ∫ ω, Real.sqrt (sqNorm₂ (x ω)) * Real.sqrt (sqNorm₂ (y ω)) ∂μ := h1.trans h2
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs

/-- Variance-form identity for `uatfUnicastSINR` when the signal inner product is square-integrable,
proving positivity of the denominator `σ_dl² + Var(...) + ...` and `0 ≤ uatfUnicastSINR`. -/
theorem uatfUnicastSINR_eq_variance_form {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U)
    (hk1 : Integrable (fun ω ↦ star (unicastChannel beta k ω) ⬝ᵥ v k ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hk2 : Integrable (fun ω ↦ ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    uatfUnicastSINR beta sigmaUlSq sigmaDlSq v w k =
      ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ v k ω
          ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 /
        (sigmaDlSq +
          (∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω -
            ∫ ω', star (unicastChannel beta k ω') ⬝ᵥ v k ω'
              ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq) +
          (∑ u ∈ Finset.univ.erase k, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq) +
          (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ w r ω‖ ^ 2
            ∂uplinkMeasure N L U M tau K sigmaUlSq)) := by
  rw [uatfUnicastSINR_def]
  congr 1
  have hvar := integral_norm_sub_integral_sq hk1 hk2
  have hsum :
      (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq) =
      (∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq) +
      ∑ u ∈ Finset.univ.erase k, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hsum, hvar]
  ring

theorem uatfUnicastSINR_den_ge_sigmaDlSq {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) {sigmaUlSq : ℝ} (sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U)
    (hk1 : Integrable (fun ω ↦ star (unicastChannel beta k ω) ⬝ᵥ v k ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hk2 : Integrable (fun ω ↦ ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    sigmaDlSq ≤
      sigmaDlSq -
        ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ v k ω
          ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 +
        (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) +
        (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ w r ω‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hle := norm_integral_sq_le_integral_norm_sq hk1 hk2
  have hk_le : ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    Finset.single_le_sum
      (f := fun u : Fin U ↦ ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ v u ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hw0 : 0 ≤ ∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ w r ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

theorem uatfUnicastSINR_nonneg {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) {sigmaUlSq sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U)
    (hk1 : Integrable (fun ω ↦ star (unicastChannel beta k ω) ⬝ᵥ v k ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hk2 : Integrable (fun ω ↦ ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    0 ≤ uatfUnicastSINR beta sigmaUlSq sigmaDlSq v w k := by
  rw [uatfUnicastSINR_def]
  have hden := (uatfUnicastSINR_den_ge_sigmaDlSq beta sigmaDlSq v w k hk1 hk2).trans_lt' hσ
  exact div_nonneg (sq_nonneg _) hden.le

theorem uatfMulticastSINR_den_ge_sigmaDlSq {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) {sigmaUlSq : ℝ} (sigmaDlSq : ℝ)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (m : Fin M) (k : Fin (K m))
    (hm1 : Integrable (fun ω ↦ star (multicastChannel eta m k ω) ⬝ᵥ w m ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hm2 : Integrable (fun ω ↦ ‖star (multicastChannel eta m k ω) ⬝ᵥ w m ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    sigmaDlSq ≤
      sigmaDlSq -
        ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ w m ω
          ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 +
        (∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ v u ω‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) +
        (∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w r ω‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hle := norm_integral_sq_le_integral_norm_sq hm1 hm2
  have hm_le : ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w m ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w r ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    Finset.single_le_sum
      (f := fun r : Fin M ↦ ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ w r ω‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ m)
  have hv0 : 0 ≤ ∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ v u ω‖ ^ 2
      ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

theorem uatfMulticastSINR_nonneg {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) {sigmaUlSq sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (m : Fin M) (k : Fin (K m))
    (hm1 : Integrable (fun ω ↦ star (multicastChannel eta m k ω) ⬝ᵥ w m ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hm2 : Integrable (fun ω ↦ ‖star (multicastChannel eta m k ω) ⬝ᵥ w m ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    0 ≤ uatfMulticastSINR eta sigmaUlSq sigmaDlSq v w m k := by
  rw [uatfMulticastSINR_def]
  have hden := (uatfMulticastSINR_den_ge_sigmaDlSq eta sigmaDlSq v w m k hm1 hm2).trans_lt' hσ
  exact div_nonneg (sq_nonneg _) hden.le

/-- Universal Cauchy--Schwarz upper bound on `uatfUnicastSINR` for any `L²`-integrable precoders. -/
theorem uatfUnicastSINR_le_cauchySchwarz {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} (hβ : ∀ n u, 0 ≤ beta n u) {sigmaUlSq sigmaDlSq : ℝ}
    (hσDl : 0 < sigmaDlSq)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (k : Fin U) (hvk_meas : Measurable (v k))
    (hvk_sq : Integrable (fun ω ↦ sqNorm₂ (v k ω)) (uplinkMeasure N L U M tau K sigmaUlSq))
    (hk1 : Integrable (fun ω ↦ star (unicastChannel beta k ω) ⬝ᵥ v k ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hk2 : Integrable (fun ω ↦ ‖star (unicastChannel beta k ω) ⬝ᵥ v k ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    uatfUnicastSINR beta sigmaUlSq sigmaDlSq v w k ≤
      ((L : ℝ) * ∑ n : Fin N, beta n k) *
        (∫ ω, sqNorm₂ (v k ω) ∂uplinkMeasure N L U M tau K sigmaUlSq) / sigmaDlSq := by
  rw [uatfUnicastSINR_def]
  have hck := hasLaw_unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hβ sigmaUlSq k
  have hck_sq : Integrable (fun ω ↦ sqNorm₂ (unicastChannel beta k ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure hck
  have hnum := norm_integral_dotProduct_sq_le
    (measurable_unicastChannel beta k).aemeasurable hvk_meas.aemeasurable hck_sq hvk_sq
  rw [integral_sqNorm₂_of_hasLaw_antennaCov (fun n ↦ hβ n k) hck] at hnum
  have hden := uatfUnicastSINR_den_ge_sigmaDlSq beta sigmaDlSq v w k hk1 hk2
  have hnum0 : 0 ≤ ((L : ℝ) * ∑ n : Fin N, beta n k) *
      (∫ ω, sqNorm₂ (v k ω) ∂uplinkMeasure N L U M tau K sigmaUlSq) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun n _ ↦ hβ n k))
      (integral_nonneg fun _ ↦ sqNorm₂_nonneg _)
  exact div_le_div₀ hnum0 hnum hσDl hden

/-- Universal Cauchy--Schwarz upper bound on `uatfMulticastSINR` for any `L²`-integrable precoders.
-/
theorem uatfMulticastSINR_le_cauchySchwarz {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} (hη : ∀ m k n, 0 ≤ eta m k n)
    {sigmaUlSq sigmaDlSq : ℝ} (hσDl : 0 < sigmaDlSq)
    (v : Fin U → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (w : Fin M → UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (m : Fin M) (k : Fin (K m)) (hwm_meas : Measurable (w m))
    (hwm_sq : Integrable (fun ω ↦ sqNorm₂ (w m ω)) (uplinkMeasure N L U M tau K sigmaUlSq))
    (hm1 : Integrable (fun ω ↦ star (multicastChannel eta m k ω) ⬝ᵥ w m ω)
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hm2 : Integrable (fun ω ↦ ‖star (multicastChannel eta m k ω) ⬝ᵥ w m ω‖ ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq)) :
    uatfMulticastSINR eta sigmaUlSq sigmaDlSq v w m k ≤
      ((L : ℝ) * ∑ n : Fin N, eta m k n) *
        (∫ ω, sqNorm₂ (w m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq) / sigmaDlSq := by
  rw [uatfMulticastSINR_def]
  have htmk := hasLaw_multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hη sigmaUlSq m k
  have htmk_sq : Integrable (fun ω ↦ sqNorm₂ (multicastChannel eta m k ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure htmk
  have hnum := norm_integral_dotProduct_sq_le
    (measurable_multicastChannel eta m k).aemeasurable hwm_meas.aemeasurable htmk_sq hwm_sq
  rw [integral_sqNorm₂_of_hasLaw_antennaCov (fun n ↦ hη m k n) htmk] at hnum
  have hden := uatfMulticastSINR_den_ge_sigmaDlSq eta sigmaDlSq v w m k hm1 hm2
  have hnum0 : 0 ≤ ((L : ℝ) * ∑ n : Fin N, eta m k n) *
      (∫ ω, sqNorm₂ (w m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun n _ ↦ hη m k n))
      (integral_nonneg fun _ ↦ sqNorm₂_nonneg _)
  exact div_le_div₀ hnum0 hnum hσDl hden

/-! ### 3. Diagonal Proper Complex Gaussian Quadratic & Cross-Channel Moments -/

private lemma hasLaw_re_im_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : ι) :
    HasLaw (fun ω ↦ (Z ω i).re) (gaussianReal 0 ((C i i).re / 2).toNNReal) P ∧
    HasLaw (fun ω ↦ (Z ω i).im) (gaussianReal 0 ((C i i).re / 2).toNNReal) P ∧
    IndepFun (fun ω ↦ (Z ω i).re) (fun ω ↦ (Z ω i).im) P := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hreal := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  let qRe : EuclideanSpace ℝ (ι ⊕ ι) := EuclideanSpace.single (Sum.inl i) (1 : ℝ)
  let qIm : EuclideanSpace ℝ (ι ⊕ ι) := EuclideanSpace.single (Sum.inr i) (1 : ℝ)
  have hRe_fn : (fun ω ↦ ⟪qRe, complexToRealEuclidean ι (Z ω)⟫_ℝ) = fun ω ↦ (Z ω i).re := by
    funext ω
    simp [qRe, EuclideanSpace.inner_single_left]
  have hIm_fn : (fun ω ↦ ⟪qIm, complexToRealEuclidean ι (Z ω)⟫_ℝ) = fun ω ↦ (Z ω i).im := by
    funext ω
    simp [qIm, EuclideanSpace.inner_single_left]
  have hRe_var : ⟪qRe, (complexGaussianRealCovariance C).toEuclideanLin qRe⟫_ℝ =
      (C i i).re / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      show qRe.ofLp = Pi.single (Sum.inl i) (1 : ℝ) from rfl]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hIm_var : ⟪qIm, (complexGaussianRealCovariance C).toEuclideanLin qIm⟫_ℝ =
      (C i i).re / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      show qIm.ofLp = Pi.single (Sum.inr i) (1 : ℝ) from rfl]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hRe_law : HasLaw (fun ω ↦ (Z ω i).re)
      (gaussianReal 0 ((C i i).re / 2).toNNReal) P := by
    have hm := (HasLaw.mk (innerSL ℝ qRe).continuous.measurable.aemeasurable
      (by simpa only [coe_innerSL_apply] using
        map_inner_multivariateGaussian (complexToRealEuclidean ι 0) qRe hS)).comp hreal
    rw [map_zero, inner_zero_right, hRe_var] at hm
    simpa only [Function.comp_def, coe_innerSL_apply, hRe_fn] using hm
  have hIm_law : HasLaw (fun ω ↦ (Z ω i).im)
      (gaussianReal 0 ((C i i).re / 2).toNNReal) P := by
    have hm := (HasLaw.mk (innerSL ℝ qIm).continuous.measurable.aemeasurable
      (by simpa only [coe_innerSL_apply] using
        map_inner_multivariateGaussian (complexToRealEuclidean ι 0) qIm hS)).comp hreal
    rw [map_zero, inner_zero_right, hIm_var] at hm
    simpa only [Function.comp_def, coe_innerSL_apply, hIm_fn] using hm
  let A : Matrix (Fin 1) (ι ⊕ ι) ℝ := Matrix.of fun _ x ↦ if x = Sum.inl i then 1 else 0
  let B : Matrix (Fin 1) (ι ⊕ ι) ℝ := Matrix.of fun _ x ↦ if x = Sum.inr i then 1 else 0
  have him : (C i i).im = 0 := by
    have hh := congrArg Complex.im (congrFun (congrFun hC.isHermitian.eq i) i)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
    linarith
  have hAB : A * complexGaussianRealCovariance C * B.transpose = 0 := by
    ext _ _
    simp [A, B, Matrix.mul_apply, him]
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hreal A B).2 hAB
  have hAe : (fun ω ↦ A.toEuclideanLin (complexToRealEuclidean ι (Z ω)) 0) =
      fun ω ↦ (Z ω i).re := by
    funext ω
    rw [congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (Matrix.toLpLin_apply (p := 2) (q := 2) A (complexToRealEuclidean ι (Z ω)))]
    simp [A, Matrix.mulVec, dotProduct]
  have hBe : (fun ω ↦ B.toEuclideanLin (complexToRealEuclidean ι (Z ω)) 0) =
      fun ω ↦ (Z ω i).im := by
    funext ω
    rw [congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (Matrix.toLpLin_apply (p := 2) (q := 2) B (complexToRealEuclidean ι (Z ω)))]
    simp [B, Matrix.mulVec, dotProduct]
  have hind_pt : IndepFun (fun ω ↦ (Z ω i).re) (fun ω ↦ (Z ω i).im) P := by
    have hm0 : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    simpa only [Function.comp_def, hAe, hBe] using hind.comp hm0 hm0
  exact ⟨hRe_law, hIm_law, hind_pt⟩

/-- Integrability and exact fourth moment `𝔼[‖Z i‖⁴] = 2 * (Re (C i i))²` for any centered
proper complex Gaussian random vector with PSD covariance `C`. -/
theorem integrable_and_integral_norm_pow_four_of_hasLaw_properComplexGaussian
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : ι) :
    Integrable (fun ω ↦ ‖Z ω i‖ ^ 4) P ∧
    ∫ ω, ‖Z ω i‖ ^ 4 ∂P = 2 * ((C i i).re) ^ 2 := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  obtain ⟨hRe, hIm, hind⟩ := hasLaw_re_im_properComplexGaussian hC hZ i
  let v := ((C i i).re / 2).toNNReal
  have hRe' : HasLaw (fun ω ↦ (Z ω i).re) (gaussianReal 0 v) P := hRe
  have hIm' : HasLaw (fun ω ↦ (Z ω i).im) (gaussianReal 0 v) P := hIm
  have hnn : 0 ≤ (C i i).re / 2 := by
    have hc := (RCLike.nonneg_iff.mp (hC.diag_nonneg (i := i))).1
    rw [RCLike.re_eq_complex_re] at hc
    linarith
  have hv : (v : ℝ) = (C i i).re / 2 := Real.coe_toNNReal _ hnn
  have hX2_int : Integrable (fun ω ↦ (Z ω i).re ^ 2) P := by
    have h0 := integrable_pow_gaussianReal 0 v 2
    rw [← hRe'.map_eq] at h0
    simpa only [Function.comp_def] using
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hRe'.aemeasurable).mp h0
  have hY2_int : Integrable (fun ω ↦ (Z ω i).im ^ 2) P := by
    have h0 := integrable_pow_gaussianReal 0 v 2
    rw [← hIm'.map_eq] at h0
    simpa only [Function.comp_def] using
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hIm'.aemeasurable).mp h0
  have hX4_int : Integrable (fun ω ↦ (Z ω i).re ^ 4) P := by
    have h0 := integrable_pow_gaussianReal 0 v 4
    rw [← hRe'.map_eq] at h0
    simpa only [Function.comp_def] using
      (integrable_map_measure (continuous_pow 4).aestronglyMeasurable hRe'.aemeasurable).mp h0
  have hY4_int : Integrable (fun ω ↦ (Z ω i).im ^ 4) P := by
    have h0 := integrable_pow_gaussianReal 0 v 4
    rw [← hIm'.map_eq] at h0
    simpa only [Function.comp_def] using
      (integrable_map_measure (continuous_pow 4).aestronglyMeasurable hIm'.aemeasurable).mp h0
  have hind2 : IndepFun (fun ω ↦ (Z ω i).re ^ 2) (fun ω ↦ (Z ω i).im ^ 2) P :=
    hind.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
  have hXY_int : Integrable (fun ω ↦ (Z ω i).re ^ 2 * (Z ω i).im ^ 2) P :=
    hind2.integrable_mul hX2_int hY2_int
  have hpt : (fun ω ↦ ‖Z ω i‖ ^ 4) =
      fun ω ↦ (Z ω i).re ^ 4 + 2 * ((Z ω i).re ^ 2 * (Z ω i).im ^ 2) + (Z ω i).im ^ 4 := by
    funext ω
    have hns : ‖Z ω i‖ ^ 2 = (Z ω i).re ^ 2 + (Z ω i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc ‖Z ω i‖ ^ 4 = (‖Z ω i‖ ^ 2) ^ 2 := by ring
      _ = ((Z ω i).re ^ 2 + (Z ω i).im ^ 2) ^ 2 := by rw [hns]
      _ = _ := by ring
  have h4xy_int :
      Integrable (fun ω ↦ (Z ω i).re ^ 4 + 2 * ((Z ω i).re ^ 2 * (Z ω i).im ^ 2)) P :=
    hX4_int.add (hXY_int.const_mul 2)
  have hint : Integrable (fun ω ↦ ‖Z ω i‖ ^ 4) P := by
    rw [hpt]
    exact h4xy_int.add hY4_int
  have hX4 : ∫ ω, (Z ω i).re ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
    rw [← integral_map hRe'.aemeasurable (continuous_pow 4).aestronglyMeasurable, hRe'.map_eq]
    simpa only [sub_zero] using integral_sub_pow_four_gaussianReal 0 v
  have hY4 : ∫ ω, (Z ω i).im ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
    rw [← integral_map hIm'.aemeasurable (continuous_pow 4).aestronglyMeasurable, hIm'.map_eq]
    simpa only [sub_zero] using integral_sub_pow_four_gaussianReal 0 v
  have hX2 : ∫ ω, (Z ω i).re ^ 2 ∂P = (v : ℝ) := by
    rw [← integral_map hRe'.aemeasurable (continuous_pow 2).aestronglyMeasurable, hRe'.map_eq]
    rw [integral_sq_gaussianReal, zero_pow (by decide), add_zero]
  have hY2 : ∫ ω, (Z ω i).im ^ 2 ∂P = (v : ℝ) := by
    rw [← integral_map hIm'.aemeasurable (continuous_pow 2).aestronglyMeasurable, hIm'.map_eq]
    rw [integral_sq_gaussianReal, zero_pow (by decide), add_zero]
  have hXY : ∫ ω, (Z ω i).re ^ 2 * (Z ω i).im ^ 2 ∂P = (v : ℝ) ^ 2 := by
    have hm : ∫ ω, (Z ω i).re ^ 2 * (Z ω i).im ^ 2 ∂P =
        (∫ ω, (Z ω i).re ^ 2 ∂P) * (∫ ω, (Z ω i).im ^ 2 ∂P) :=
      hind2.integral_mul_eq_mul_integral hX2_int.aestronglyMeasurable hY2_int.aestronglyMeasurable
    rw [hm, hX2, hY2, sq]
  refine ⟨hint, ?_⟩
  rw [hpt, integral_add h4xy_int hY4_int, integral_add hX4_int (hXY_int.const_mul 2),
    integral_const_mul, hX4, hXY, hY4, hv]
  ring

/-- Second moment and squared second moment of a weighted quadratic form `∑ i, a i * ‖Z i‖²`
for any centered diagonal proper complex Gaussian vector `Z ~ CN(0, diag(d))`. -/
theorem integral_weighted_sqNorm_of_diagonal {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (d i : ℂ))) P)
    (a : ι → ℝ) :
    Integrable (fun ω ↦ (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ^ 2) P ∧
    ∫ ω, (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ∂P = ∑ i : ι, a i * d i ∧
    ∫ ω, (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ^ 2 ∂P =
      (∑ i : ι, a i * d i) ^ 2 + ∑ i : ι, (a i * d i) ^ 2 := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hC : C.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hd i
  have hnorm2_int : ∀ i : ι, Integrable (fun ω ↦ ‖Z ω i‖ ^ 2) P := fun i ↦ by
    have h0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) C i
    simp only [Pi.zero_apply, sub_zero] at h0
    rw [← hZ.map_eq] at h0
    exact (integrable_map_measure
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 2).aestronglyMeasurable
      hZ.aemeasurable).mp h0
  have hnorm2_val : ∀ i : ι, ∫ ω, ‖Z ω i‖ ^ 2 ∂P = d i := fun i ↦ by
    have h0 := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) hC i
    simp only [Pi.zero_apply, sub_zero, C, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h0
    have hmeas : AEStronglyMeasurable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) (Measure.map Z P) :=
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 2).aestronglyMeasurable
    rw [← integral_map hZ.aemeasurable hmeas, hZ.map_eq]
    exact h0
  have hind_coord : ∀ {i j : ι}, i ≠ j →
      IndepFun (fun ω ↦ ‖Z ω i‖ ^ 2) (fun ω ↦ ‖Z ω j‖ ^ 2) P := by
    intro i j hij
    let A : Matrix (Fin 1) ι ℂ := Matrix.of fun _ k ↦ if k = i then 1 else 0
    let B : Matrix (Fin 1) ι ℂ := Matrix.of fun _ k ↦ if k = j then 1 else 0
    have hACB : A * C * Bᴴ = 0 := by
      ext _ _
      simp [A, B, C, Matrix.mul_apply, hij]
    have hind := indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure hC hZ hACB
    have hA : (fun ω ↦ ‖(A *ᵥ Z ω) 0‖ ^ 2) = fun ω ↦ ‖Z ω i‖ ^ 2 := by
      funext ω; simp [A, Matrix.mulVec, dotProduct]
    have hB : (fun ω ↦ ‖(B *ᵥ Z ω) 0‖ ^ 2) = fun ω ↦ ‖Z ω j‖ ^ 2 := by
      funext ω; simp [B, Matrix.mulVec, dotProduct]
    have hm0 : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) := by fun_prop
    have hind' := hind.comp hm0 hm0
    change (fun ω ↦ ‖(A *ᵥ Z ω) 0‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ ‖(B *ᵥ Z ω) 0‖ ^ 2) at hind'
    rwa [hA, hB] at hind'
  have hpair_int : ∀ i j : ι, Integrable (fun ω ↦ (a i * a j) * (‖Z ω i‖ ^ 2 * ‖Z ω j‖ ^ 2)) P :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have h4 := (integrable_and_integral_norm_pow_four_of_hasLaw_properComplexGaussian
          hC hZ i).1
        have hsq : (fun ω ↦ (a i * a i) * (‖Z ω i‖ ^ 2 * ‖Z ω i‖ ^ 2)) =
            fun ω ↦ (a i * a i) * ‖Z ω i‖ ^ 4 := funext fun _ ↦ by ring
        rw [hsq]
        exact h4.const_mul _
      · exact ((hind_coord hij).integrable_mul (hnorm2_int i) (hnorm2_int j)).const_mul _
  have hpair_val : ∀ i j : ι,
      ∫ ω, (a i * a j) * (‖Z ω i‖ ^ 2 * ‖Z ω j‖ ^ 2) ∂P =
        (a i * d i) * (a j * d j) + if i = j then (a i * d i) ^ 2 else 0 := fun i j ↦ by
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      have h4 := (integrable_and_integral_norm_pow_four_of_hasLaw_properComplexGaussian hC hZ i).2
      have hsq : (fun ω ↦ ‖Z ω i‖ ^ 2 * ‖Z ω i‖ ^ 2) = fun ω ↦ ‖Z ω i‖ ^ 4 :=
        funext fun _ ↦ by ring
      rw [hsq, h4]
      simp [C]; ring
    · have hm : ∫ ω, ‖Z ω i‖ ^ 2 * ‖Z ω j‖ ^ 2 ∂P =
          (∫ ω, ‖Z ω i‖ ^ 2 ∂P) * (∫ ω, ‖Z ω j‖ ^ 2 ∂P) :=
        (hind_coord hij).integral_mul_eq_mul_integral
          (hnorm2_int i).aestronglyMeasurable (hnorm2_int j).aestronglyMeasurable
      rw [hm, hnorm2_val i, hnorm2_val j]
      simp [hij]
      ring
  have hsq_exp : (fun ω ↦ (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (a i * a j) * (‖Z ω i‖ ^ 2 * ‖Z ω j‖ ^ 2) := by
    funext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_sq : Integrable (fun ω ↦ (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ^ 2) P := by
    rw [hsq_exp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j
  have hval1 : ∫ ω, (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ∂P = ∑ i : ι, a i * d i := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hnorm2_int i).const_mul (a i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hnorm2_val i]
  have hval2 : ∫ ω, (∑ i : ι, a i * ‖Z ω i‖ ^ 2) ^ 2 ∂P =
      (∑ i : ι, a i * d i) ^ 2 + ∑ i : ι, (a i * d i) ^ 2 := by
    rw [hsq_exp, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
    have hsum_ij : (∑ i : ι, ∫ ω, ∑ j : ι, (a i * a j) * (‖Z ω i‖ ^ 2 * ‖Z ω j‖ ^ 2) ∂P) =
        ∑ i : ι, ∑ j : ι, ((a i * d i) * (a j * d j) + if i = j then (a i * d i) ^ 2 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
        exact Finset.sum_congr rfl fun j _ ↦ hpair_val i j
    rw [hsum_ij]
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  exact ⟨hint_sq, hval1, hval2⟩

theorem sum_fin_mul_rauOf {N L : ℕ} (f : Fin N → ℝ) :
    (∑ i : Fin (N * L), f (rauOf N L i)) = (L : ℝ) * ∑ n : Fin N, f n := by
  have hsum : (∑ i : Fin (N * L), f (rauOf N L i)) = ∑ p : Fin N × Fin L, f p.1 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    mul_comm]

private lemma integrable_and_integral_eq_zero_of_hasLaw_diagonal {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ι → ℂ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hX : HasLaw X (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (a i : ℂ))) P)
    (i : ι) :
    Integrable (fun ω ↦ X ω i) P ∧ ∫ ω, X ω i ∂P = 0 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let C : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ (a j : ℂ)
  have hC : C.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j; exact_mod_cast ha j
  have hXi_int : Integrable (fun ω ↦ X ω i) P := by
    have h0 := (memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C i 1 (by simp)).integrable
      le_rfl
    rw [← hX.map_eq] at h0
    exact (integrable_map_measure (continuous_apply i).aestronglyMeasurable
      hX.aemeasurable).mp h0
  obtain ⟨hRe, hIm, _⟩ := hasLaw_re_im_properComplexGaussian hC hX i
  have hRe0 : ∫ ω, (X ω i).re ∂P = 0 := by
    change ∫ ω, id ((X ω i).re) ∂P = 0
    rw [← integral_map hRe.aemeasurable continuous_id.aestronglyMeasurable, hRe.map_eq]
    exact integral_id_gaussianReal
  have hIm0 : ∫ ω, (X ω i).im ∂P = 0 := by
    change ∫ ω, id ((X ω i).im) ∂P = 0
    rw [← integral_map hIm.aemeasurable continuous_id.aestronglyMeasurable, hIm.map_eq]
    exact integral_id_gaussianReal
  refine ⟨hXi_int, Complex.ext ?_ ?_⟩
  · have hc := Complex.reCLM.integral_comp_comm hXi_int
    simpa only [Complex.reCLM_apply, Complex.zero_re] using hc.symm.trans hRe0
  · have hc := Complex.imCLM.integral_comp_comm hXi_int
    simpa only [Complex.imCLM_apply, Complex.zero_im] using hc.symm.trans hIm0

/-- Exact integrability, zero mean, and second moment `𝔼[‖star X ⬝ᵥ Y‖²] = ∑ i, a i * 𝔼[‖Y i‖²]`
for an arbitrary `L²`-integrable `Y` independent of a centered diagonal proper complex Gaussian
vector `X ~ CN(0, diag(a))`. -/
theorem integral_dotProduct_of_indepFun_left_diagonal {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℂ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hX : HasLaw X (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (a i : ℂ))) P)
    (hY_meas : AEMeasurable Y P) (hY2 : ∀ i, Integrable (fun ω ↦ ‖Y ω i‖ ^ 2) P)
    (hXY : IndepFun X Y P) :
    Integrable (fun ω ↦ star (X ω) ⬝ᵥ Y ω) P ∧
    Integrable (fun ω ↦ ‖star (X ω) ⬝ᵥ Y ω‖ ^ 2) P ∧
    ∫ ω, star (X ω) ⬝ᵥ Y ω ∂P = 0 ∧
    ∫ ω, ‖star (X ω) ⬝ᵥ Y ω‖ ^ 2 ∂P = ∑ i : ι, a i * ∫ ω, ‖Y ω i‖ ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  have hC : C.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast ha i
  have hX_int : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦
    (integrable_and_integral_eq_zero_of_hasLaw_diagonal ha hX i).1
  have hX_mean : ∀ i, ∫ ω, X ω i ∂P = 0 := fun i ↦
    (integrable_and_integral_eq_zero_of_hasLaw_diagonal ha hX i).2
  have hX_cov_int : ∀ i j, Integrable (fun ω ↦ star (X ω i) * X ω j) P := fun i j ↦ by
    have h0 := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C j i
    simp only [Pi.zero_apply, sub_zero] at h0
    rw [← hX.map_eq] at h0
    have hmeas : AEStronglyMeasurable (fun z : ι → ℂ ↦ z j * star (z i)) (Measure.map X P) :=
      (by fun_prop : Continuous fun z : ι → ℂ ↦ z j * star (z i)).aestronglyMeasurable
    have hint := (integrable_map_measure hmeas hX.aemeasurable).mp h0
    simpa only [Function.comp_def, mul_comm] using hint
  have hX_cov : ∀ i j, ∫ ω, star (X ω i) * X ω j ∂P = if i = j then (a i : ℂ) else 0 :=
    fun i j ↦ by
      have h0 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC j i
      simp only [Pi.zero_apply, sub_zero, C, Matrix.diagonal_apply] at h0
      have hmeas : AEStronglyMeasurable (fun z : ι → ℂ ↦ z j * star (z i)) (Measure.map X P) :=
        (by fun_prop : Continuous fun z : ι → ℂ ↦ z j * star (z i)).aestronglyMeasurable
      have hmap : ∫ ω, X ω j * star (X ω i) ∂P =
          ∫ z, z j * star (z i) ∂(properComplexGaussianMeasure (0 : ι → ℂ) C) := by
        rw [← integral_map hX.aemeasurable hmeas, hX.map_eq]
      simp_rw [mul_comm (star (X _ i)) (X _ j)]
      rw [hmap, h0]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  have hYi_ae : ∀ i, AEMeasurable (fun ω ↦ Y ω i) P := fun i ↦
    (measurable_pi_apply i).comp_aemeasurable hY_meas
  have hY_int : ∀ i, Integrable (fun ω ↦ Y ω i) P := fun i ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hY2 i))
      (hYi_ae i).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Y ω i‖ - 1)]
  have hY_mul_int : ∀ i j, Integrable (fun ω ↦ Y ω i * star (Y ω j)) P := fun i j ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Y ω i * star (Y ω j)) P :=
      ((hYi_ae i).mul (continuous_star.measurable.comp_aemeasurable
        (hYi_ae j))).aestronglyMeasurable
    refine Integrable.mono' (((hY2 i).add (hY2 j)).div_const 2) hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_star]
    dsimp only [Pi.div_apply, Pi.add_apply]
    nlinarith [sq_nonneg (‖Y ω i‖ - ‖Y ω j‖)]
  have hterm1_int : ∀ i, Integrable (fun ω ↦ star (X ω i) * Y ω i) P := fun i ↦ by
    have hind := hXY.comp (continuous_star.measurable.comp (measurable_pi_apply i))
      (measurable_pi_apply i)
    exact hind.integrable_mul (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hX_int i))
      (hY_int i)
  have hterm1_val : ∀ i, ∫ ω, star (X ω i) * Y ω i ∂P = 0 := fun i ↦ by
    have hfx : Measurable (fun x : ι → ℂ ↦ star (x i)) :=
      continuous_star.measurable.comp (measurable_pi_apply i)
    have hfy : Measurable (fun y : ι → ℂ ↦ y i) := measurable_pi_apply i
    have hind := hXY.comp hfx hfy
    have hmul := hind.integral_mul_eq_mul_integral
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hX_int i)).aestronglyMeasurable
      (hY_int i).aestronglyMeasurable
    change ∫ ω, star (X ω i) * Y ω i ∂P = (∫ ω, star (X ω i) ∂P) * (∫ ω, Y ω i ∂P) at hmul
    rw [hmul]
    have hstar : ∫ ω, star (X ω i) ∂P = star (∫ ω, X ω i ∂P) := by
      simpa only [Complex.star_def] using integral_conj (f := fun ω ↦ X ω i) (μ := P)
    rw [hstar, hX_mean i, star_zero, zero_mul]
  have hdot_int : Integrable (fun ω ↦ star (X ω) ⬝ᵥ Y ω) P := by
    simp only [dotProduct, Pi.star_apply]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm1_int i
  have hdot_val : ∫ ω, star (X ω) ⬝ᵥ Y ω ∂P = 0 := by
    simp only [dotProduct, Pi.star_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm1_int i]
    exact Finset.sum_eq_zero fun i _ ↦ hterm1_val i
  have hpair_int : ∀ i j,
      Integrable (fun ω ↦ (star (X ω i) * X ω j) * (Y ω i * star (Y ω j))) P := fun i j ↦ by
    have hf : Measurable (fun x : ι → ℂ ↦ star (x i) * x j) :=
      Continuous.measurable
        ((continuous_star.comp (continuous_apply i)).mul (continuous_apply j))
    have hg : Measurable (fun y : ι → ℂ ↦ y i * star (y j)) :=
      Continuous.measurable
        ((continuous_apply i).mul (continuous_star.comp (continuous_apply j)))
    exact (hXY.comp hf hg).integrable_mul (hX_cov_int i j) (hY_mul_int i j)
  have hpair_val : ∀ i j,
      ∫ ω, (star (X ω i) * X ω j) * (Y ω i * star (Y ω j)) ∂P =
        if i = j then (a i : ℂ) * ((∫ ω, ‖Y ω i‖ ^ 2 ∂P : ℝ) : ℂ) else 0 := fun i j ↦ by
    have hf : Measurable (fun x : ι → ℂ ↦ star (x i) * x j) :=
      Continuous.measurable
        ((continuous_star.comp (continuous_apply i)).mul (continuous_apply j))
    have hg : Measurable (fun y : ι → ℂ ↦ y i * star (y j)) :=
      Continuous.measurable
        ((continuous_apply i).mul (continuous_star.comp (continuous_apply j)))
    have hmul := (hXY.comp hf hg).integral_mul_eq_mul_integral
      (hX_cov_int i j).aestronglyMeasurable (hY_mul_int i j).aestronglyMeasurable
    change ∫ ω, (star (X ω i) * X ω j) * (Y ω i * star (Y ω j)) ∂P =
      (∫ ω, star (X ω i) * X ω j ∂P) * (∫ ω, Y ω i * star (Y ω j) ∂P) at hmul
    rw [hmul, hX_cov i j]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      congr 1
      have hsq : (fun ω ↦ Y ω i * star (Y ω i)) = fun ω ↦ ((‖Y ω i‖ ^ 2 : ℝ) : ℂ) := by
        funext ω
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      exact integral_complex_ofReal
    · simp [hij]
  have hsq_exp : (fun ω ↦ (star (X ω) ⬝ᵥ Y ω) * star (star (X ω) ⬝ᵥ Y ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (star (X ω i) * X ω j) * (Y ω i * star (Y ω j)) := by
    funext ω
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq_c_int :
      Integrable (fun ω ↦ (star (X ω) ⬝ᵥ Y ω) * star (star (X ω) ⬝ᵥ Y ω)) P := by
    rw [hsq_exp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j
  have hnorm_eq : (fun ω ↦ ‖star (X ω) ⬝ᵥ Y ω‖ ^ 2) =
      fun ω ↦ ((star (X ω) ⬝ᵥ Y ω) * star (star (X ω) ⬝ᵥ Y ω)).re := by
    funext ω
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_int : Integrable (fun ω ↦ ‖star (X ω) ⬝ᵥ Y ω‖ ^ 2) P := by
    rw [hnorm_eq]
    exact Complex.reCLM.integrable_comp hsq_c_int
  have hnorm_val : ∫ ω, ‖star (X ω) ⬝ᵥ Y ω‖ ^ 2 ∂P = ∑ i : ι, a i * ∫ ω, ‖Y ω i‖ ^ 2 ∂P := by
    have hcomm := Complex.reCLM.integral_comp_comm hsq_c_int
    simp only [Complex.reCLM_apply] at hcomm
    rw [hnorm_eq, hcomm, hsq_exp]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
    have hinner :
        (∑ i : ι, ∫ ω, ∑ j : ι, (star (X ω i) * X ω j) * (Y ω i * star (Y ω j)) ∂P) =
          ∑ i : ι, (a i : ℂ) * ((∫ ω, ‖Y ω i‖ ^ 2 ∂P : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
      simp_rw [hpair_val]
      simp
    rw [hinner]
    simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨hdot_int, hnorm_int, hdot_val, hnorm_val⟩

/-- Variance additivity `𝔼[‖(A + E)ᴴ V‖²] = 𝔼[‖Aᴴ V‖²] + ∑ i, a i * 𝔼[‖V i‖²]` when `E` is a
centered diagonal proper complex Gaussian vector independent of `F ↦ (A F, V F)`. -/
theorem integral_norm_add_dotProduct_sq_of_indepFun {ι α Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {E : Ω → ι → ℂ} {F : Ω → α} {A V : α → ι → ℂ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hE : HasLaw E (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (a i : ℂ))) P)
    (hF : Measurable F) (hEF : IndepFun E F P) (hA : Measurable A) (hV : Measurable V)
    (hZ1_sq : Integrable (fun ω ↦ ‖star (A (F ω)) ⬝ᵥ V (F ω)‖ ^ 2) P)
    (hV2 : ∀ i, Integrable (fun ω ↦ ‖V (F ω) i‖ ^ 2) P) :
    Integrable (fun ω ↦ star (A (F ω) + E ω) ⬝ᵥ V (F ω)) P ∧
    Integrable (fun ω ↦ ‖star (A (F ω) + E ω) ⬝ᵥ V (F ω)‖ ^ 2) P ∧
    ∫ ω, star (A (F ω) + E ω) ⬝ᵥ V (F ω) ∂P =
      ∫ ω, star (A (F ω)) ⬝ᵥ V (F ω) ∂P ∧
    ∫ ω, ‖star (A (F ω) + E ω) ⬝ᵥ V (F ω)‖ ^ 2 ∂P =
      (∫ ω, ‖star (A (F ω)) ⬝ᵥ V (F ω)‖ ^ 2 ∂P) +
        ∑ i : ι, a i * ∫ ω, ‖V (F ω) i‖ ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hE.isProbabilityMeasure
  let Z1 : Ω → ℂ := fun ω ↦ star (A (F ω)) ⬝ᵥ V (F ω)
  let Z2 : Ω → ℂ := fun ω ↦ star (E ω) ⬝ᵥ V (F ω)
  have hV_meas : Measurable (fun ω ↦ V (F ω)) := hV.comp hF
  have hA_meas : Measurable (fun ω ↦ A (F ω)) := hA.comp hF
  have hZ1_meas : Measurable Z1 := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (continuous_star.measurable.comp ((measurable_pi_apply i).comp hA_meas)).mul
      ((measurable_pi_apply i).comp hV_meas)
  have hZ1_int : Integrable Z1 P := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hZ1_sq)
      hZ1_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Z1 ω‖ - 1)]
  obtain ⟨hZ2_int, hZ2_sq_int, hZ2_val, hZ2_sq_val⟩ :=
    integral_dotProduct_of_indepFun_left_diagonal ha hE hV_meas.aemeasurable hV2
      (hEF.comp measurable_id hV)
  have hsum_fn : (fun ω ↦ star (A (F ω) + E ω) ⬝ᵥ V (F ω)) = fun ω ↦ Z1 ω + Z2 ω := by
    funext ω
    simp [Z1, Z2, star_add, add_dotProduct]
  have hsum_int : Integrable (fun ω ↦ star (A (F ω) + E ω) ⬝ᵥ V (F ω)) P := by
    rw [hsum_fn]
    exact hZ1_int.add hZ2_int
  have hsum_val : ∫ ω, star (A (F ω) + E ω) ⬝ᵥ V (F ω) ∂P = ∫ ω, Z1 ω ∂P := by
    rw [hsum_fn, integral_add hZ1_int hZ2_int, hZ2_val, add_zero]
  have hE_int : ∀ i, Integrable (fun ω ↦ E ω i) P := fun i ↦
    (integrable_and_integral_eq_zero_of_hasLaw_diagonal ha hE i).1
  have hE_mean : ∀ i, ∫ ω, E ω i ∂P = 0 := fun i ↦
    (integrable_and_integral_eq_zero_of_hasLaw_diagonal ha hE i).2
  have hcross_term_int : ∀ i, Integrable (fun ω ↦ (Z1 ω * star (V (F ω) i)) * E ω i) P :=
    fun i ↦ by
      let g : α → ℂ := fun p ↦ (star (A p) ⬝ᵥ V p) * star (V p i)
      have hg_meas : Measurable g := by
        have hdot : Measurable (fun p : α ↦ star (A p) ⬝ᵥ V p) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            (continuous_star.measurable.comp ((measurable_pi_apply j).comp hA)).mul
              ((measurable_pi_apply j).comp hV)
        exact hdot.mul (continuous_star.measurable.comp ((measurable_pi_apply i).comp hV))
      have hg_int : Integrable (fun ω ↦ Z1 ω * star (V (F ω) i)) P := by
        refine Integrable.mono' ((hZ1_sq.add (hV2 i)).div_const 2)
          (hg_meas.comp hF).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [norm_mul, norm_star]
        dsimp only [Pi.div_apply, Pi.add_apply]
        nlinarith [sq_nonneg (‖Z1 ω‖ - ‖V (F ω) i‖)]
      have hind := (hEF.symm).comp hg_meas (measurable_pi_apply i)
      exact hind.integrable_mul hg_int (hE_int i)
  have hcross_term_val : ∀ i, ∫ ω, (Z1 ω * star (V (F ω) i)) * E ω i ∂P = 0 := fun i ↦ by
    let g : α → ℂ := fun p ↦ (star (A p) ⬝ᵥ V p) * star (V p i)
    have hg_meas : Measurable g := by
      have hdot : Measurable (fun p : α ↦ star (A p) ⬝ᵥ V p) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          (continuous_star.measurable.comp ((measurable_pi_apply j).comp hA)).mul
            ((measurable_pi_apply j).comp hV)
      exact hdot.mul (continuous_star.measurable.comp ((measurable_pi_apply i).comp hV))
    have hg_int : Integrable (fun ω ↦ Z1 ω * star (V (F ω) i)) P := by
      refine Integrable.mono' ((hZ1_sq.add (hV2 i)).div_const 2)
        (hg_meas.comp hF).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_star]
      dsimp only [Pi.div_apply, Pi.add_apply]
      nlinarith [sq_nonneg (‖Z1 ω‖ - ‖V (F ω) i‖)]
    have hmul := (hEF.symm).comp hg_meas (measurable_pi_apply i)
    have hint_mul := hmul.integral_mul_eq_mul_integral hg_int.aestronglyMeasurable
      (hE_int i).aestronglyMeasurable
    change (∫ ω, (Z1 ω * star (V (F ω) i)) * E ω i ∂P) =
      (∫ ω, Z1 ω * star (V (F ω) i) ∂P) * (∫ ω, E ω i ∂P) at hint_mul
    rw [hint_mul, hE_mean i, mul_zero]
  have hcross_c_exp : (fun ω ↦ Z1 ω * star (Z2 ω)) =
      fun ω ↦ ∑ i : ι, (Z1 ω * star (V (F ω) i)) * E ω i := by
    funext ω
    simp only [Z2, dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross_c_int : Integrable (fun ω ↦ Z1 ω * star (Z2 ω)) P := by
    rw [hcross_c_exp]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hcross_term_int i
  have hcross_re_int : Integrable (fun ω ↦ 2 * (Z1 ω * star (Z2 ω)).re) P :=
    (Complex.reCLM.integrable_comp hcross_c_int).const_mul 2
  have hcross_re_val : ∫ ω, 2 * (Z1 ω * star (Z2 ω)).re ∂P = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hcross_c_int
    simp only [Complex.reCLM_apply] at hcomm
    have hzero : (∑ i : ι, ∫ ω, (Z1 ω * star (V (F ω) i)) * E ω i ∂P) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcross_term_val i
    rw [integral_const_mul, hcomm, hcross_c_exp,
      integral_finsetSum Finset.univ fun i _ ↦ hcross_term_int i, hzero, Complex.zero_re, mul_zero]
  have hsq_pt : (fun ω ↦ ‖star (A (F ω) + E ω) ⬝ᵥ V (F ω)‖ ^ 2) =
      fun ω ↦ ‖Z1 ω‖ ^ 2 + ‖Z2 ω‖ ^ 2 + 2 * (Z1 ω * star (Z2 ω)).re := by
    funext ω
    have hsum1 : star (A (F ω) + E ω) ⬝ᵥ V (F ω) = Z1 ω + Z2 ω := by
      simp [Z1, Z2, star_add, add_dotProduct]
    rw [hsum1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
  have h12_int : Integrable (fun ω ↦ ‖Z1 ω‖ ^ 2 + ‖Z2 ω‖ ^ 2) P :=
    hZ1_sq.add hZ2_sq_int
  have hsq_int : Integrable (fun ω ↦ ‖star (A (F ω) + E ω) ⬝ᵥ V (F ω)‖ ^ 2) P := by
    rw [hsq_pt]
    exact h12_int.add hcross_re_int
  have hsq_val : ∫ ω, ‖star (A (F ω) + E ω) ⬝ᵥ V (F ω)‖ ^ 2 ∂P =
      (∫ ω, ‖Z1 ω‖ ^ 2 ∂P) + ∑ i : ι, a i * ∫ ω, ‖V (F ω) i‖ ^ 2 ∂P := by
    rw [hsq_pt, integral_add h12_int hcross_re_int, integral_add hZ1_sq hZ2_sq_int,
      hZ2_sq_val, hcross_re_val, add_zero]
  exact ⟨hsum_int, hsq_int, hsum_val, hsq_val⟩

theorem integral_norm_sq_coord_of_hasLaw_antennaCov {N L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin (N * L) → ℂ} {d : Fin N → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hZ : HasLaw Z (properComplexGaussianMeasure 0 (antennaCov N L d)) P)
    (i : Fin (N * L)) :
    Integrable (fun ω ↦ ‖Z ω i‖ ^ 2) P ∧ ∫ ω, ‖Z ω i‖ ^ 2 ∂P = d (rauOf N L i) := by
  have hC : (antennaCov N L d).PosSemidef := posSemidef_antennaCov N L hd
  have h0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
    (antennaCov N L d) i
  have h1 := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) hC i
  simp only [Pi.zero_apply, sub_zero, antennaCov_apply_same, Complex.ofReal_re] at h0 h1
  have hint : Integrable (fun ω ↦ ‖Z ω i‖ ^ 2) P := by
    rw [← hZ.map_eq] at h0
    exact (integrable_map_measure
      (by fun_prop : Continuous fun z : Fin (N * L) → ℂ ↦ ‖z i‖ ^ 2).aestronglyMeasurable
      hZ.aemeasurable).mp h0
  have hval : ∫ ω, ‖Z ω i‖ ^ 2 ∂P = d (rauOf N L i) := by
    have hmeas : AEStronglyMeasurable (fun z : Fin (N * L) → ℂ ↦ ‖z i‖ ^ 2) (Measure.map Z P) :=
      (by fun_prop : Continuous fun z : Fin (N * L) → ℂ ↦ ‖z i‖ ^ 2).aestronglyMeasurable
    rw [← integral_map hZ.aemeasurable hmeas, hZ.map_eq]
    exact h1
  exact ⟨hint, hval⟩

theorem indepFun_blockProjection_inl_inl {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hPhi : Phiᴴ * Phi = 1) {k u : Fin U} (hku : u ≠ k) :
    IndepFun (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inl k))
      (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inl u))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (iIndepFun_blockProjection hσ hPhi).indepFun (by simp [hku.symm])

theorem indepFun_blockProjection_inl_inr {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hPhi : Phiᴴ * Phi = 1) (k : Fin U) (r : Fin M) :
    IndepFun (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inl k))
      (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inr r))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (iIndepFun_blockProjection hσ hPhi).indepFun (by simp)

theorem indepFun_blockProjection_inr_inr {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hPhi : Phiᴴ * Phi = 1) {m r : Fin M} (hmr : r ≠ m) :
    IndepFun (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inr m))
      (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω (Sum.inr r))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (iIndepFun_blockProjection hσ hPhi).indepFun (by simp [hmr.symm])

theorem unicastChannel_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannel beta u ω = fun i ↦
      (Real.sqrt (beta (rauOf N L i) u) : ℂ) * (blockProjection Phi ω (Sum.inl u)).1 i := by
  ext i
  simp [unicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal]

theorem multicastChannel_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) (ω : UplinkSampleSpace N L U M K tau) :
    multicastChannel eta m k ω = fun i ↦
      (Real.sqrt (eta m k (rauOf N L i)) : ℂ) * (blockProjection Phi ω (Sum.inr m)).1 k i := by
  ext i
  simp [multicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal]

end Papers.arxiv_2203_04547
