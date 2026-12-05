module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.Cdf
public import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions

/-!
# Core Definitions for Wireless Backhaul Secrecy with Colluding Eavesdroppers

This module collects the core definitions and unfolding APIs for `arXiv:2212.13931v1`, covering
Bernoulli backhaul reliability, colluding MRC eavesdropper SNRs, secrecy metrics (NZSR, SOP, ESR),
deterministic tie-breaking transmitter selectors, multinomial index sets, and the six transmitter
selection schemes (`MIN-ES`, `TTS`, `OTS` under `BKU` and `BKA`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat Topology

/-! ### Bernoulli Backhaul and Colluding MRC Eavesdropper Definitions -/

/-- Bernoulli probability measure on `Bool` assigning probability $s$ to `true` and $1 - s$ to
`false`. -/
def bernoulliBool (s : ℝ) : Measure Bool :=
  ENNReal.ofReal s • Measure.dirac true + ENNReal.ofReal (1 - s) • Measure.dirac false

/-- Definitional unfolding lemma for `bernoulliBool`. -/
lemma bernoulliBool_def (s : ℝ) :
    bernoulliBool s =
      ENNReal.ofReal s • Measure.dirac true + ENNReal.ofReal (1 - s) • Measure.dirac false :=
  rfl

/-- Total eavesdropping SNR $\Gamma_{\mathrm{SE}}^{(n)} = \sum_{k=1}^K |h_{\mathrm{SE}}^{(n,k)}|^2$
obtained by maximal-ratio combining across $K$ colluding eavesdroppers for transmitter $n$. -/
def colludingEavesSNR {Ω : Type*} {N K : ℕ} (hSqSE : Fin N → Fin K → Ω → ℝ)
    (n : Fin N) (ω : Ω) : ℝ :=
  ∑ k : Fin K, hSqSE n k ω

/-- Definitional unfolding lemma for `colludingEavesSNR`. -/
lemma colludingEavesSNR_def {Ω : Type*} {N K : ℕ} (hSqSE : Fin N → Fin K → Ω → ℝ)
    (n : Fin N) :
    colludingEavesSNR hSqSE n = fun ω ↦ ∑ k : Fin K, hSqSE n k ω := rfl

/-- Pointwise evaluation of `colludingEavesSNR`. -/
@[simp, grind =]
lemma colludingEavesSNR_apply {Ω : Type*} {N K : ℕ} (hSqSE : Fin N → Fin K → Ω → ℝ)
    (n : Fin N) (ω : Ω) :
    colludingEavesSNR hSqSE n ω = ∑ k : Fin K, hSqSE n k ω := rfl

/-- Partial-fraction CDF weight
$\frac{\prod_{m=1}^K \lambda_{\mathrm{E}}^{(m)}}{\lambda_{\mathrm{E}}^{(k)}
\prod_{j \ne k} (\lambda_{\mathrm{E}}^{(j)} - \lambda_{\mathrm{E}}^{(k)})}$
for $K$ colluding eavesdroppers with pairwise distinct rates. -/
def hypoDistinctWeight {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∏ m : Fin K, lamE m) / (lamE k * ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k))

/-- Definitional unfolding lemma for `hypoDistinctWeight`. -/
lemma hypoDistinctWeight_def {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) :
    hypoDistinctWeight lamE k =
      (∏ m : Fin K, lamE m) / (lamE k * ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k)) := rfl

/-- Pointwise evaluation of `hypoDistinctWeight`. -/
@[simp, grind =]
lemma hypoDistinctWeight_apply {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) :
    hypoDistinctWeight lamE k =
      (∏ m : Fin K, lamE m) / (lamE k * ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k)) := rfl

/-- Partial-fraction PDF weight
$\frac{\prod_{m=1}^K \lambda_{\mathrm{E}}^{(m)}}
{\prod_{j \ne k} (\lambda_{\mathrm{E}}^{(j)} - \lambda_{\mathrm{E}}^{(k)})}$
for $K$ colluding eavesdroppers with pairwise distinct rates. -/
def hypoDistinctPDFWeight {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∏ m : Fin K, lamE m) / ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k)

/-- Definitional unfolding lemma for `hypoDistinctPDFWeight`. -/
lemma hypoDistinctPDFWeight_def {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) :
    hypoDistinctPDFWeight lamE k =
      (∏ m : Fin K, lamE m) / ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k) := rfl

/-- Pointwise evaluation of `hypoDistinctPDFWeight`. -/
@[simp, grind =]
lemma hypoDistinctPDFWeight_apply {K : ℕ} (lamE : Fin K → ℝ) (k : Fin K) :
    hypoDistinctPDFWeight lamE k =
      (∏ m : Fin K, lamE m) / ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k) := rfl

/-! ### Instantaneous SNR Ratio, Secrecy Rate, NZSR, SOP, and ESR -/

/-- Instantaneous SNR ratio $\Gamma_{\mathrm{R}} = \frac{1 + \Gamma_{\mathrm{SD}}}{1 +
\Gamma_{\mathrm{SE}}}$ for active transmission. -/
def snrRatio {Ω : Type*} (γSD γSE : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 + γSD ω) / (1 + γSE ω)

/-- Definitional unfolding lemma for `snrRatio`. -/
lemma snrRatio_def {Ω : Type*} (γSD γSE : Ω → ℝ) :
    snrRatio γSD γSE = fun ω ↦ (1 + γSD ω) / (1 + γSE ω) := rfl

/-- Pointwise evaluation of `snrRatio`. -/
@[simp, grind =]
lemma snrRatio_apply {Ω : Type*} (γSD γSE : Ω → ℝ) (ω : Ω) :
    snrRatio γSD γSE ω = (1 + γSD ω) / (1 + γSE ω) := rfl

/-- Backhaul-gated end-to-end SNR ratio: equals $\frac{1 + \Gamma_{\mathrm{SD}}}{1 +
\Gamma_{\mathrm{SE}}}$ when $B(\omega)$ is `true`, and $1$ when $B(\omega)$ is `false`. -/
def gatedSnrRatio {Ω : Type*} (B : Ω → Bool) (γSD γSE : Ω → ℝ) (ω : Ω) : ℝ :=
  if B ω then (1 + γSD ω) / (1 + γSE ω) else 1

/-- Definitional unfolding lemma for `gatedSnrRatio`. -/
lemma gatedSnrRatio_def {Ω : Type*} (B : Ω → Bool) (γSD γSE : Ω → ℝ) :
    gatedSnrRatio B γSD γSE = fun ω ↦ if B ω then (1 + γSD ω) / (1 + γSE ω) else 1 := rfl

/-- Pointwise evaluation of `gatedSnrRatio`. -/
@[simp, grind =]
lemma gatedSnrRatio_apply {Ω : Type*} (B : Ω → Bool) (γSD γSE : Ω → ℝ) (ω : Ω) :
    gatedSnrRatio B γSD γSE ω = if B ω then (1 + γSD ω) / (1 + γSE ω) else 1 := rfl

/-- Instantaneous achievable secrecy rate $C_S = \max\{\log_2(\Gamma_{\mathrm{R}}), 0\}$ in bits
per channel use (Eq. (5) of `arXiv:2212.13931v1`). -/
def secrecyRate {Ω : Type*} (r : Ω → ℝ) (ω : Ω) : ℝ :=
  max (Real.logb 2 (r ω)) 0

/-- Definitional unfolding lemma for `secrecyRate`. -/
lemma secrecyRate_def {Ω : Type*} (r : Ω → ℝ) :
    secrecyRate r = fun ω ↦ max (Real.logb 2 (r ω)) 0 := rfl

/-- Pointwise evaluation of `secrecyRate`. -/
@[simp, grind =]
lemma secrecyRate_apply {Ω : Type*} (r : Ω → ℝ) (ω : Ω) :
    secrecyRate r ω = max (Real.logb 2 (r ω)) 0 := rfl

/-- Non-zero secrecy rate (NZSR) $\mathcal{P}_{\mathrm{NZ}} = \mathbb{P}[C_S > 0]$
(Eq. (7) of `arXiv:2212.13931v1`). -/
def nzsr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) : ℝ :=
  P.real {ω | 0 < secrecyRate r ω}

/-- Definitional unfolding lemma for `nzsr`. -/
lemma nzsr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) :
    nzsr P r = P.real {ω | 0 < secrecyRate r ω} := rfl

/-- Pointwise evaluation of `nzsr`. -/
@[simp, grind =]
lemma nzsr_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) :
    nzsr P r = P.real {ω | 0 < secrecyRate r ω} := rfl

/-- Secrecy outage probability (SOP) $\mathcal{P}_{\mathrm{out}}(R_{th}) = \mathbb{P}[C_S \le
R_{th}]$ for threshold secrecy rate $R_{th}$ (Eq. (8) of `arXiv:2212.13931v1`). -/
def sop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) (rTh : ℝ) : ℝ :=
  P.real {ω | secrecyRate r ω ≤ rTh}

/-- Definitional unfolding lemma for `sop`. -/
lemma sop_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) (rTh : ℝ) :
    sop P r rTh = P.real {ω | secrecyRate r ω ≤ rTh} := rfl

/-- Pointwise evaluation of `sop`. -/
@[simp, grind =]
lemma sop_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) (rTh : ℝ) :
    sop P r rTh = P.real {ω | secrecyRate r ω ≤ rTh} := rfl

/-- Ergodic secrecy rate (ESR) $\mathcal{C}_{\mathrm{erg}} = \mathbb{E}[C_S]$
(Eq. (9) of `arXiv:2212.13931v1`). -/
def esr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) : ℝ :=
  ∫ ω, secrecyRate r ω ∂P

/-- Definitional unfolding lemma for `esr`. -/
lemma esr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) :
    esr P r = ∫ ω, secrecyRate r ω ∂P := rfl

/-- Pointwise evaluation of `esr`. -/
@[simp, grind =]
lemma esr_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : Ω → ℝ) :
    esr P r = ∫ ω, secrecyRate r ω ∂P := rfl

/-! ### Deterministic Measurable Transmitter Selectors & Active Subsets -/

/-- Deterministic tie-breaking minimum-index selector on a nonempty finite subset `S` of `Fin N`. -/
def argMinFinset {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) : Fin N :=
  (S.filter fun i ↦ f i = S.inf' hS f).min'
    ((Finset.exists_mem_eq_inf' hS f).imp fun _ ⟨ha, hfa⟩ ↦ Finset.mem_filter.mpr ⟨ha, hfa.symm⟩)

/-- Definitional unfolding lemma for `argMinFinset`. -/
lemma argMinFinset_def {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    argMinFinset S hS f =
      (S.filter fun i ↦ f i = S.inf' hS f).min'
        ((Finset.exists_mem_eq_inf' hS f).imp
          fun _ ⟨ha, hfa⟩ ↦ Finset.mem_filter.mpr ⟨ha, hfa.symm⟩) := rfl

/-- Deterministic tie-breaking maximum-index selector on a nonempty finite subset `S` of `Fin N`. -/
def argMaxFinset {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) : Fin N :=
  (S.filter fun i ↦ f i = S.sup' hS f).min'
    ((Finset.exists_mem_eq_sup' hS f).imp fun _ ⟨ha, hfa⟩ ↦ Finset.mem_filter.mpr ⟨ha, hfa.symm⟩)

/-- Definitional unfolding lemma for `argMaxFinset`. -/
lemma argMaxFinset_def {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    argMaxFinset S hS f =
      (S.filter fun i ↦ f i = S.sup' hS f).min'
        ((Finset.exists_mem_eq_sup' hS f).imp
          fun _ ⟨ha, hfa⟩ ↦ Finset.mem_filter.mpr ⟨ha, hfa.symm⟩) := rfl

/-- Deterministic tie-breaking minimum-index selector on `Fin N` (`N ≥ 1`). -/
def argMinFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) : Fin N :=
  argMinFinset Finset.univ Finset.univ_nonempty f

/-- Definitional unfolding lemma for `argMinFin`. -/
lemma argMinFin_def {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    argMinFin f = argMinFinset Finset.univ Finset.univ_nonempty f := rfl

/-- Deterministic tie-breaking maximum-index selector on `Fin N` (`N ≥ 1`). -/
def argMaxFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) : Fin N :=
  argMaxFinset Finset.univ Finset.univ_nonempty f

/-- Definitional unfolding lemma for `argMaxFin`. -/
lemma argMaxFin_def {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    argMaxFin f = argMaxFinset Finset.univ Finset.univ_nonempty f := rfl

/-- Subset of transmitters in `Fin N` whose backhaul link is active (`B n ω = true`). -/
def activeTransmitters {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (ω : Ω) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ B n ω = true

/-- Definitional unfolding lemma for `activeTransmitters`. -/
lemma activeTransmitters_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) :
    activeTransmitters B = fun ω ↦ Finset.univ.filter fun n ↦ B n ω = true := rfl

/-- Pointwise evaluation of `activeTransmitters`. -/
@[simp, grind =]
lemma activeTransmitters_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (ω : Ω) :
    activeTransmitters B ω = Finset.univ.filter fun n ↦ B n ω = true := rfl

/-! ### Multinomial Indices, Partial Fractions, and Selection-Scheme SNR Ratios -/

/-- Multinomial index set $\mathcal{M}^{(n)}$ of $K$-tuples summing to $n$. -/
def multiIndexSet (K n : ℕ) : Finset (Fin K → ℕ) :=
  Finset.piAntidiag Finset.univ n

/-- Definitional unfolding lemma for `multiIndexSet`. -/
lemma multiIndexSet_def (K n : ℕ) :
    multiIndexSet K n = Finset.piAntidiag Finset.univ n := rfl

/-- Multinomial coefficient $\binom{n}{i_1,\dots,i_K}$. -/
def multiCoeff {K : ℕ} (i : Fin K → ℕ) : ℕ :=
  Nat.multinomial Finset.univ i

/-- Definitional unfolding lemma for `multiCoeff`. -/
lemma multiCoeff_def {K : ℕ} (i : Fin K → ℕ) :
    multiCoeff i = Nat.multinomial Finset.univ i := rfl

/-- Pointwise evaluation of `multiCoeff`. -/
@[simp, grind =]
lemma multiCoeff_apply {K : ℕ} (i : Fin K → ℕ) :
    multiCoeff i = Nat.multinomial Finset.univ i := rfl

/-- Effective colluding eavesdropper decay rate $\tilde{\lambda}_{\mathrm{E}}(\mathbf{i}) =
\sum_{k=1}^K i_k \lambda_{\mathrm{E}}^{(k)}$. -/
def tildeLamE {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, (i k : ℝ) * lamE k

/-- Definitional unfolding lemma for `tildeLamE`. -/
lemma tildeLamE_def {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) :
    tildeLamE lamE i = ∑ k : Fin K, (i k : ℝ) * lamE k := rfl

/-- Pointwise evaluation of `tildeLamE`. -/
@[simp, grind =]
lemma tildeLamE_apply {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) :
    tildeLamE lamE i = ∑ k : Fin K, (i k : ℝ) * lamE k := rfl

/-- Multinomial hypoexponential weight $\binom{n}{i_1,\dots,i_K} \prod_{k=1}^K w_k^{i_k}$. -/
def hypoMinWeight {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) : ℝ :=
  (multiCoeff i : ℝ) * ∏ k : Fin K, hypoDistinctWeight lamE k ^ i k

/-- Definitional unfolding lemma for `hypoMinWeight`. -/
lemma hypoMinWeight_def {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) :
    hypoMinWeight lamE i =
      (multiCoeff i : ℝ) * ∏ k : Fin K, hypoDistinctWeight lamE k ^ i k := rfl

/-- Pointwise evaluation of `hypoMinWeight`. -/
@[simp, grind =]
lemma hypoMinWeight_apply {K : ℕ} (lamE : Fin K → ℝ) (i : Fin K → ℕ) :
    hypoMinWeight lamE i =
      (multiCoeff i : ℝ) * ∏ k : Fin K, hypoDistinctWeight lamE k ^ i k := rfl

/-- Closed-form value of $\int_1^\infty \frac{e^{-a(x-1)}}{(x + c)^{m+1}}\,dx$. -/
def expPoleTail (a c : ℝ) (m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (m ! : ℝ)) * a ^ m * Real.exp (a * (1 + c)) *
    (Real.expIntegralE1 (a * (1 + c)) -
      Real.exp (-(a * (1 + c))) *
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / (a * (1 + c)) ^ (j + 1))

/-- Definitional unfolding lemma for `expPoleTail`. -/
lemma expPoleTail_def (a c : ℝ) (m : ℕ) :
    expPoleTail a c m =
      ((-1 : ℝ) ^ m / (m ! : ℝ)) * a ^ m * Real.exp (a * (1 + c)) *
        (Real.expIntegralE1 (a * (1 + c)) -
          Real.exp (-(a * (1 + c))) *
            ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / (a * (1 + c)) ^ (j + 1)) := rfl

/-- Pointwise evaluation of `expPoleTail`. -/
@[simp, grind =]
lemma expPoleTail_apply (a c : ℝ) (m : ℕ) :
    expPoleTail a c m =
      ((-1 : ℝ) ^ m / (m ! : ℝ)) * a ^ m * Real.exp (a * (1 + c)) *
        (Real.expIntegralE1 (a * (1 + c)) -
          Real.exp (-(a * (1 + c))) *
            ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / (a * (1 + c)) ^ (j + 1)) := rfl

/-- Residue at $x = 0$ in the OTS partial-fraction decomposition. -/
def otsZeroRes {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) : ℝ :=
  (∏ k : Fin K, a k ^ i k)⁻¹

/-- Definitional unfolding lemma for `otsZeroRes`. -/
lemma otsZeroRes_def {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) :
    otsZeroRes a i = (∏ k : Fin K, a k ^ i k)⁻¹ := rfl

/-- Pointwise evaluation of `otsZeroRes`. -/
@[simp, grind =]
lemma otsZeroRes_apply {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) :
    otsZeroRes a i = (∏ k : Fin K, a k ^ i k)⁻¹ := rfl

/-- Coefficient of $(x + a_k)^{-j}$ in the OTS partial-fraction decomposition. -/
def otsPoleRes {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) (k : Fin K) (j : ℕ) : ℝ :=
  -(∏ m : Fin K, a m ^ i m)⁻¹ *
    ∑ m ∈ Finset.Icc j (i k),
      TauCeti.Probability.hypoexponentialCoeff
        (fun p : Σ k' : Fin K, Fin (i k') ↦ a p.1) (a k) m / a k ^ (m + 1 - j)

/-- Definitional unfolding lemma for `otsPoleRes`. -/
lemma otsPoleRes_def {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) (k : Fin K) (j : ℕ) :
    otsPoleRes a i k j =
      -(∏ m : Fin K, a m ^ i m)⁻¹ *
        ∑ m ∈ Finset.Icc j (i k),
          TauCeti.Probability.hypoexponentialCoeff
            (fun p : Σ k' : Fin K, Fin (i k') ↦ a p.1) (a k) m / a k ^ (m + 1 - j) := rfl

/-- Pointwise evaluation of `otsPoleRes`. -/
@[simp, grind =]
lemma otsPoleRes_apply {K : ℕ} (a : Fin K → ℝ) (i : Fin K → ℕ) (k : Fin K) (j : ℕ) :
    otsPoleRes a i k j =
      -(∏ m : Fin K, a m ^ i m)⁻¹ *
        ∑ m ∈ Finset.Icc j (i k),
          TauCeti.Probability.hypoexponentialCoeff
            (fun p : Σ k' : Fin K, Fin (i k') ↦ a p.1) (a k) m / a k ^ (m + 1 - j) := rfl

/-- Minimum colluding eavesdropper SNR across all transmitters (`MIN-ES-BKU`, Eq. (10)). -/
def minEavesSnrBku {N : ℕ} [NeZero N] {Ω : Type*} (SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun n ↦ SE n ω

/-- Definitional unfolding lemma for `minEavesSnrBku`. -/
lemma minEavesSnrBku_def {N : ℕ} [NeZero N] {Ω : Type*} (SE : Fin N → Ω → ℝ) :
    minEavesSnrBku SE = fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun n ↦ SE n ω := rfl

/-- Pointwise evaluation of `minEavesSnrBku`. -/
@[simp, grind =]
lemma minEavesSnrBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (SE : Fin N → Ω → ℝ) (ω : Ω) :
    minEavesSnrBku SE ω = Finset.univ.inf' Finset.univ_nonempty fun n ↦ SE n ω := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `MIN-ES-BKU`. -/
def snrRatioMinEsBku {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  let nStar := argMinFin fun n ↦ SE n ω
  gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω

/-- Definitional unfolding lemma for `snrRatioMinEsBku`. -/
lemma snrRatioMinEsBku_def {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioMinEsBku B SD SE = fun ω ↦
      let nStar := argMinFin fun n ↦ SE n ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- Pointwise evaluation of `snrRatioMinEsBku`. -/
@[simp, grind =]
lemma snrRatioMinEsBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioMinEsBku B SD SE ω =
      let nStar := argMinFin fun n ↦ SE n ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- Effective minimum colluding eavesdropper SNR among active backhaul links (`MIN-ES-BKA`). -/
def minEavesSnrBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    (activeTransmitters B ω).inf' hS fun n ↦ SE n ω
  else 0

/-- Definitional unfolding lemma for `minEavesSnrBka`. -/
lemma minEavesSnrBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (SE : Fin N → Ω → ℝ) :
    minEavesSnrBka B SE = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        (activeTransmitters B ω).inf' hS fun n ↦ SE n ω
      else 0 := rfl

/-- Pointwise evaluation of `minEavesSnrBka`. -/
@[simp, grind =]
lemma minEavesSnrBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SE : Fin N → Ω → ℝ) (ω : Ω) :
    minEavesSnrBka B SE ω =
      if hS : (activeTransmitters B ω).Nonempty then
        (activeTransmitters B ω).inf' hS fun n ↦ SE n ω
      else 0 := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `MIN-ES-BKA`. -/
def snrRatioMinEsBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    let nStar := argMinFinset (activeTransmitters B ω) hS fun n ↦ SE n ω
    snrRatio (SD nStar) (SE nStar) ω
  else 1

/-- Definitional unfolding lemma for `snrRatioMinEsBka`. -/
lemma snrRatioMinEsBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioMinEsBka B SD SE = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMinFinset (activeTransmitters B ω) hS fun n ↦ SE n ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

/-- Pointwise evaluation of `snrRatioMinEsBka`. -/
@[simp, grind =]
lemma snrRatioMinEsBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioMinEsBka B SD SE ω =
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMinFinset (activeTransmitters B ω) hS fun n ↦ SE n ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

/-- Maximum destination SNR across all transmitters (`TTS-BKU`, Eq. (20)). -/
def maxDestSnrBku {N : ℕ} [NeZero N] {Ω : Type*} (SD : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ SD n ω

/-- Definitional unfolding lemma for `maxDestSnrBku`. -/
lemma maxDestSnrBku_def {N : ℕ} [NeZero N] {Ω : Type*} (SD : Fin N → Ω → ℝ) :
    maxDestSnrBku SD = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ SD n ω := rfl

/-- Pointwise evaluation of `maxDestSnrBku`. -/
@[simp, grind =]
lemma maxDestSnrBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (SD : Fin N → Ω → ℝ) (ω : Ω) :
    maxDestSnrBku SD ω = Finset.univ.sup' Finset.univ_nonempty fun n ↦ SD n ω := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `TTS-BKU`. -/
def snrRatioTtsBku {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  let nStar := argMaxFin fun n ↦ SD n ω
  gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω

/-- Definitional unfolding lemma for `snrRatioTtsBku`. -/
lemma snrRatioTtsBku_def {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioTtsBku B SD SE = fun ω ↦
      let nStar := argMaxFin fun n ↦ SD n ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- Pointwise evaluation of `snrRatioTtsBku`. -/
@[simp, grind =]
lemma snrRatioTtsBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioTtsBku B SD SE ω =
      let nStar := argMaxFin fun n ↦ SD n ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- Effective maximum destination SNR among active backhaul links (`TTS-BKA`, Eq. (25)). -/
def maxDestSnrBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    (activeTransmitters B ω).sup' hS fun n ↦ SD n ω
  else 0

/-- Definitional unfolding lemma for `maxDestSnrBka`. -/
lemma maxDestSnrBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool) (SD : Fin N → Ω → ℝ) :
    maxDestSnrBka B SD = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        (activeTransmitters B ω).sup' hS fun n ↦ SD n ω
      else 0 := rfl

/-- Pointwise evaluation of `maxDestSnrBka`. -/
@[simp, grind =]
lemma maxDestSnrBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD : Fin N → Ω → ℝ) (ω : Ω) :
    maxDestSnrBka B SD ω =
      if hS : (activeTransmitters B ω).Nonempty then
        (activeTransmitters B ω).sup' hS fun n ↦ SD n ω
      else 0 := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `TTS-BKA`. -/
def snrRatioTtsBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ SD n ω
    snrRatio (SD nStar) (SE nStar) ω
  else 1

/-- Definitional unfolding lemma for `snrRatioTtsBka`. -/
lemma snrRatioTtsBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioTtsBka B SD SE = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ SD n ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

/-- Pointwise evaluation of `snrRatioTtsBka`. -/
@[simp, grind =]
lemma snrRatioTtsBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioTtsBka B SD SE ω =
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ SD n ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for optimal transmitter selection
without backhaul activity knowledge (`OTS-BKU`, Eq. (30)). -/
def snrRatioOtsBku {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  let nStar := argMaxFin fun n ↦ snrRatio (SD n) (SE n) ω
  gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω

/-- Definitional unfolding lemma for `snrRatioOtsBku`. -/
lemma snrRatioOtsBku_def {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioOtsBku B SD SE = fun ω ↦
      let nStar := argMaxFin fun n ↦ snrRatio (SD n) (SE n) ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- Pointwise evaluation of `snrRatioOtsBku`. -/
@[simp, grind =]
lemma snrRatioOtsBku_apply {N : ℕ} [NeZero N] {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioOtsBku B SD SE ω =
      let nStar := argMaxFin fun n ↦ snrRatio (SD n) (SE n) ω
      gatedSnrRatio (B nStar) (SD nStar) (SE nStar) ω := rfl

/-- End-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for optimal transmitter selection
with backhaul activity knowledge (`OTS-BKA`, Eq. (33)). -/
def snrRatioOtsBka {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  if hS : (activeTransmitters B ω).Nonempty then
    let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ snrRatio (SD n) (SE n) ω
    snrRatio (SD nStar) (SE nStar) ω
  else 1

/-- Definitional unfolding lemma for `snrRatioOtsBka`. -/
lemma snrRatioOtsBka_def {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) :
    snrRatioOtsBka B SD SE = fun ω ↦
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ snrRatio (SD n) (SE n) ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

/-- Pointwise evaluation of `snrRatioOtsBka`. -/
@[simp, grind =]
lemma snrRatioOtsBka_apply {N : ℕ} {Ω : Type*} (B : Fin N → Ω → Bool)
    (SD SE : Fin N → Ω → ℝ) (ω : Ω) :
    snrRatioOtsBka B SD SE ω =
      if hS : (activeTransmitters B ω).Nonempty then
        let nStar := argMaxFinset (activeTransmitters B ω) hS fun n ↦ snrRatio (SD n) (SE n) ω
        snrRatio (SD nStar) (SE nStar) ω
      else 1 := rfl

end Papers.arxiv_2212_13931
