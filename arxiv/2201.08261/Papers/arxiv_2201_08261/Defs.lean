module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santini, Giulia Rafaiani, Massimo
   Battaglioni, Franco Chiaraluce, Marco Baldi, "Optimization of a Reed-Solomon code-based
   protocol against blockchain data availability attacks", arXiv:2201.08261 (v1),
   https://arxiv.org/abs/2201.08261. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomonProduct
public import PaperLib.Probability.CoveringHittingTimes.GroupCouponMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shared Definitions for the ASBK Reed–Solomon Data Availability Analysis (`arXiv:2201.08261v1`)

This module introduces the shared mathematical definitions inside
`namespace Papers.arxiv_2201_08261` for the analysis of the ASBK two-dimensional Reed–Solomon
data availability sampling protocol in Paolo Santini, Giulia Rafaiani, Massimo Battaglioni,
Franco Chiaraluce, and Marco Baldi, *Optimization of a Reed-Solomon code-based protocol against
blockchain data availability attacks* (`arXiv:2201.08261v1`), built directly on canonical
`TauCeti` / `PaperLib` carriers (`CodingTheory.reedSolomonProductCode`,
`ProbabilityTheory.groupCouponMeasure`, `ProbabilityTheory.groupCouponCount`,
`ProbabilityTheory.stadjeGroupProb`).

Every definition uses a non-`@[expose]` `public section` paired with `_def`, `@[simp, grind =]`
`_apply`/`_iff` API lemmas so downstream proof modules never unfold definitions directly.

## Main declarations

* `Papers.arxiv_2201_08261.twoDRSMinRecoveryFrac`: exact minimum non-erased symbol fraction
  $\gamma = \frac{n'^2 - (n' - k' + 1)^2 + 1}{n'^2}$ for a symmetric $n' \times n'$ 2D-RS code.
* `Papers.arxiv_2201_08261.twoDRSAsympRecoveryFrac`: asymptotic recovery threshold
  $R'(2 - R') = 1 - (1 - R')^2$.
* `Papers.arxiv_2201_08261.revealedFraction`: revealed symbol fraction
  $\varphi(n, \beta, c) = 1 - \beta + c / n$.
* `Papers.arxiv_2201_08261.noDecThreshold`: strict-CDF threshold $x_{\mathrm{NoDec}}$ for
  condition A ($\varphi < \gamma$), together with the compiled paper's off-by-one expression
  `noDecThresholdPaper`.
* `Papers.arxiv_2201_08261.prNoDec`, `Papers.arxiv_2201_08261.prNoDecPaper`: exact
  group-coupon probability $\mathrm{Pr}[\textsf{NoDec}]$ that full nodes cannot decode when all
  queries are answered, and the paper's off-by-one variant.
* `Papers.arxiv_2201_08261.prDenyOfCount`,
  `Papers.arxiv_2201_08261.adversarialSuccessProb`: conditional evasion probability
  $\mathrm{Pr}[\textsf{Deny}]$ and combined adversarial success probability (`eq:eps`).
* `Papers.arxiv_2201_08261.expectedDistinctSamples`: expected union size
  $x^* = n\left(1 - (1 - s/n)^m\right)$ (`eq:xstardef`).
* `Papers.arxiv_2201_08261.simplifiedSuccessProb`,
  `Papers.arxiv_2201_08261.simplifiedSuccessProbReal`: simplified-model adversarial success
  probability $\epsilon$ (`prop:probability`, `eq:epsilon`).
* `Papers.arxiv_2201_08261.componentDim`, `Papers.arxiv_2201_08261.blockHeaderBits`,
  `Papers.arxiv_2201_08261.downloadedDataBits`: blockchain code-dimension, header-size, and
  light-node download-size formulas from `results.tex`.

## Source correspondence

* `background.tex`: , ,
  .
* `buterin.tex`: ,
  , .
* `implementation.tex`: ,
  , , ,
  , .
* `results.tex`: component dimension $k'$, Merkle header size
  $2 n' \ell_{\mathcal{H}}$, and downloaded data $\ell_D$.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_08261

open Real

/-! ### 2D Reed–Solomon Recovery Fractions and ASBK Protocol Probabilities -/

/-- Exact minimum fraction $\gamma$ of non-erased symbols needed to guarantee full recovery in a
symmetric 2D-RS product code of component length $n'$ and component dimension $k'$ (`eq:gamma`). -/
def twoDRSMinRecoveryFrac (n' k' : ℕ) : ℝ :=
  (((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) / ((n' : ℝ) ^ 2))

/-- Unfolded definition lemma for `twoDRSMinRecoveryFrac`. -/
theorem twoDRSMinRecoveryFrac_def (n' k' : ℕ) :
    twoDRSMinRecoveryFrac n' k' =
      (((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) / ((n' : ℝ) ^ 2)) := by
  rw [twoDRSMinRecoveryFrac]

/-- Asymptotic 2D-RS recovery threshold $1 - (1 - R')^2 = R'(2 - R')$ (`eq:gamma`). -/
def twoDRSAsympRecoveryFrac (R' : ℝ) : ℝ :=
  R' * (2 - R')

/-- Unfolded definition lemma for `twoDRSAsympRecoveryFrac`. -/
theorem twoDRSAsympRecoveryFrac_def (R' : ℝ) :
    twoDRSAsympRecoveryFrac R' = R' * (2 - R') := by
  rw [twoDRSAsympRecoveryFrac]

/-- Fraction $\varphi = 1 - \beta + c / n$ of symbols available to honest full nodes after all
light-node queries are answered, given initial hidden fraction $\beta$ and $c = |J \cap E|$
discovered hidden symbols (`eq:decode_coordinates`). -/
def revealedFraction (n : ℕ) (beta : ℝ) (c : ℕ) : ℝ :=
  1 - beta + (c : ℝ) / (n : ℝ)

/-- Unfolded definition lemma for `revealedFraction`. -/
theorem revealedFraction_def (n : ℕ) (beta : ℝ) (c : ℕ) :
    revealedFraction n beta c = 1 - beta + (c : ℝ) / (n : ℝ) := by
  rw [revealedFraction]

/-- Strict integer threshold $x_{\mathrm{NoDec}} = \lceil (\gamma + \beta - 1)n \rceil$ such that
for integer $t = |J \cap E|$, $(1 - \beta + t/n) < \gamma \iff t < x_{\mathrm{NoDec}}$ when
$(\gamma + \beta - 1)n$ is an integer $M$ (`buterin.tex` condition A). -/
def noDecThreshold (gamma beta : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((gamma + beta - 1) * (n : ℝ))

/-- Unfolded definition lemma for `noDecThreshold`. -/
theorem noDecThreshold_def (gamma beta : ℝ) (n : ℕ) :
    noDecThreshold gamma beta n = Nat.ceil ((gamma + beta - 1) * (n : ℝ)) := by
  rw [noDecThreshold]

/-- Off-by-one threshold $(\gamma + \beta - 1)n - 1$ written in `buterin.tex:87` when plugging into
the strict CDF  $\mathrm{Pr}[t < x]$. -/
def noDecThresholdPaper (gamma beta : ℝ) (n : ℕ) : ℕ :=
  noDecThreshold gamma beta n - 1

/-- Unfolded definition lemma for `noDecThresholdPaper`. -/
theorem noDecThresholdPaper_def (gamma beta : ℝ) (n : ℕ) :
    noDecThresholdPaper gamma beta n = noDecThreshold gamma beta n - 1 := by
  rw [noDecThresholdPaper]

/-- Exact probability $\mathrm{Pr}[\textsf{NoDec}]$ that the full nodes gather strictly fewer than
`noDecThreshold gamma beta n` hidden symbols (`buterin.tex:85-90`), evaluated via
`ProbabilityTheory.stadjeGroupProb`. -/
def prNoDec (n m s w : ℕ) (gamma beta : ℝ) : ℝ :=
  let x := noDecThreshold gamma beta n
  if x = 0 then 0 else ProbabilityTheory.stadjeGroupProb (x - 1) w n m s

/-- Unfolded definition lemma for `prNoDec`. -/
theorem prNoDec_def (n m s w : ℕ) (gamma beta : ℝ) :
    prNoDec n m s w gamma beta =
      if noDecThreshold gamma beta n = 0 then 0
      else ProbabilityTheory.stadjeGroupProb (noDecThreshold gamma beta n - 1) w n m s := by
  rw [prNoDec]

/-- Probability evaluated at the paper's stated off-by-one cutoff
$x = (\gamma + \beta - 1)n - 1$ (`buterin.tex:87`), evaluated via
`ProbabilityTheory.stadjeGroupProb`. -/
def prNoDecPaper (n m s w : ℕ) (gamma beta : ℝ) : ℝ :=
  let x := noDecThresholdPaper gamma beta n
  if x = 0 then 0 else ProbabilityTheory.stadjeGroupProb (x - 1) w n m s

/-- Unfolded definition lemma for `prNoDecPaper`. -/
theorem prNoDecPaper_def (n m s w : ℕ) (gamma beta : ℝ) :
    prNoDecPaper n m s w gamma beta =
      if noDecThresholdPaper gamma beta n = 0 then 0
      else ProbabilityTheory.stadjeGroupProb (noDecThresholdPaper gamma beta n - 1) w n m s := by
  rw [prNoDecPaper]

/-- Conditional adversary success probability $\mathrm{Pr}[\textsf{Deny}]$ that at least one of $m$
independent light nodes draws all $s$ queries outside a hidden subset of size $d$ out of $u$
distinct queried symbols. -/
def prDenyOfCount (u d s m : ℕ) : ℝ :=
  1 - (1 - ((u - d).choose s : ℝ) / (u.choose s : ℝ)) ^ m

/-- Unfolded definition lemma for `prDenyOfCount`. -/
theorem prDenyOfCount_def (u d s m : ℕ) :
    prDenyOfCount u d s m =
      1 - (1 - ((u - d).choose s : ℝ) / (u.choose s : ℝ)) ^ m := by
  rw [prDenyOfCount]

/-- Combined adversarial success probability combining decoding failure and light-node evasion:
$\epsilon = \mathrm{Pr}[\textsf{NoDec}] +
  (1 - \mathrm{Pr}[\textsf{NoDec}])\,\mathrm{Pr}[\textsf{Deny}]$ (`eq:eps`). -/
def adversarialSuccessProb (pNoDec pDeny : ℝ) : ℝ :=
  pNoDec + (1 - pNoDec) * pDeny

/-- Unfolded definition lemma for `adversarialSuccessProb`. -/
theorem adversarialSuccessProb_def (pNoDec pDeny : ℝ) :
    adversarialSuccessProb pNoDec pDeny = pNoDec + (1 - pNoDec) * pDeny := by
  rw [adversarialSuccessProb]

/-! ### Simplified Theoretical Model and Asymptotics (`implementation.tex`) -/

/-- Expected number $x^* = n\bigl(1 - (1 - s/n)^m\bigr)$ of distinct symbols requested by $m$
independent light nodes each sampling $s$ distinct symbols out of $n$ (`eq:xstardef`). -/
def expectedDistinctSamples (n m s : ℕ) : ℝ :=
  (n : ℝ) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ m)

/-- Unfolded definition lemma for `expectedDistinctSamples`. -/
theorem expectedDistinctSamples_def (n m s : ℕ) :
    expectedDistinctSamples n m s =
      (n : ℝ) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ m) := by
  rw [expectedDistinctSamples]

/-- Real-argument binomial falling product $\binom{x}{s} = \frac{1}{s!} \prod_{j=0}^{s-1} (x - j)$
for evaluating the simplified model formula (`eq:epsilon`) when $x^*$ is a real expectation. -/
def realChoose (x : ℝ) (s : ℕ) : ℝ :=
  (∏ j ∈ Finset.range s, (x - (j : ℝ))) / (s.factorial : ℝ)

/-- Unfolded definition lemma for `realChoose`. -/
theorem realChoose_def (x : ℝ) (s : ℕ) :
    realChoose x s = (∏ j ∈ Finset.range s, (x - (j : ℝ))) / (s.factorial : ℝ) := by
  rw [realChoose]

@[simp, grind =]
theorem realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by
  simp [realChoose]

/-- Exact agreement between `realChoose (n : ℝ) s` and `(n.choose s : ℝ)`. -/
theorem realChoose_natCast (n s : ℕ) : realChoose (n : ℝ) s = (n.choose s : ℝ) := by
  rw [realChoose]
  have hprod : (∏ j ∈ Finset.range s, ((n : ℝ) - (j : ℝ))) = (n.descFactorial s : ℝ) := by
    induction s with
    | zero => simp
    | succ s ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        rcases le_or_gt s n with hsn | hns
        · rw [Nat.cast_mul, Nat.cast_sub hsn]
          ring
        · have hzero : n.descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hns
          simp [hzero]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp

/-- Simplified-model adversarial success probability (`prop:probability`, `eq:epsilon`):
$1$ if $x^* < \gamma n$, and $1 - \left(1 - \frac{\binom{\gamma n - 1}{s}}{\binom{x^*}{s}}\right)^m$
otherwise, with $\gamma n$ passed as its integer threshold `gN` ($\gamma n$). -/
def simplifiedSuccessProb (n m s gN : ℕ) : ℝ :=
  let xStar := expectedDistinctSamples n m s
  if xStar < (gN : ℝ) then 1
  else 1 - (1 - (((gN - 1).choose s : ℝ) / realChoose xStar s)) ^ m

/-- Unfolded definition lemma for `simplifiedSuccessProb`. -/
theorem simplifiedSuccessProb_def (n m s gN : ℕ) :
    simplifiedSuccessProb n m s gN =
      if expectedDistinctSamples n m s < (gN : ℝ) then 1
      else 1 -
        (1 - (((gN - 1).choose s : ℝ) / realChoose (expectedDistinctSamples n m s) s)) ^ m := by
  rw [simplifiedSuccessProb]

/-- Real-parameter version of `simplifiedSuccessProb` (`prop:probability`, `eq:epsilon`) accepting
an arbitrary threshold `gN : ℝ` (modeling $\gamma n \in \mathbb{R}$) using `realChoose`. -/
def simplifiedSuccessProbReal (n m s : ℕ) (gN : ℝ) : ℝ :=
  let xStar := expectedDistinctSamples n m s
  if xStar < gN then 1
  else 1 - (1 - realChoose (gN - 1) s / realChoose xStar s) ^ m

/-- Unfolded definition lemma for `simplifiedSuccessProbReal`. -/
theorem simplifiedSuccessProbReal_def (n m s : ℕ) (gN : ℝ) :
    simplifiedSuccessProbReal n m s gN =
      if expectedDistinctSamples n m s < gN then 1
      else 1 -
        (1 - realChoose (gN - 1) s / realChoose (expectedDistinctSamples n m s) s) ^ m := by
  rw [simplifiedSuccessProbReal]

/-- Asymptotic sample-count approximation $s_{\mathrm{med}} =
\frac{\ln\bigl(1 - (1 - \epsilon)^{1/m}\bigr)}{\ln \gamma}$ (`eq:medium_s_approx`). -/
def mediumSampleApprox (eps gamma : ℝ) (m : ℕ) : ℝ :=
  Real.log (1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ))) / Real.log gamma

/-- Unfolded definition lemma for `mediumSampleApprox`. -/
theorem mediumSampleApprox_def (eps gamma : ℝ) (m : ℕ) :
    mediumSampleApprox eps gamma m =
      Real.log (1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ))) / Real.log gamma := by
  rw [mediumSampleApprox]

/-- Large-network logarithmic sample-count approximation
$s_{\mathrm{asymp}} = \frac{\ln m + \ln(1 / \epsilon)}{\ln(1 / (R'(2 - R')))}$ (`eq:s_approx`). -/
def asympSampleApprox (m : ℕ) (eps R' : ℝ) : ℝ :=
  (Real.log (m : ℝ) + Real.log (1 / eps)) / Real.log (1 / twoDRSAsympRecoveryFrac R')

/-- Unfolded definition lemma for `asympSampleApprox`. -/
theorem asympSampleApprox_def (m : ℕ) (eps R' : ℝ) :
    asympSampleApprox m eps R' =
      (Real.log (m : ℝ) + Real.log (1 / eps)) / Real.log (1 / twoDRSAsympRecoveryFrac R') := by
  rw [asympSampleApprox]

/-! ### Practical Block-Parameter Formulas (`results.tex`) -/

/-- Component Reed–Solomon dimension $k' = \lceil \sqrt{\ell_b / \log_2 q} \rceil$ needed to pack
an $\ell_b$-bit block over $\mathbb{F}_q$ into a $k' \times k'$ square (`results.tex:7`). -/
def componentDim (ellB : ℕ) (q : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt ((ellB : ℝ) / Real.logb 2 (q : ℝ)))

/-- Unfolded definition lemma for `componentDim`. -/
theorem componentDim_def (ellB q : ℕ) :
    componentDim ellB q = Nat.ceil (Real.sqrt ((ellB : ℝ) / Real.logb 2 (q : ℝ))) := by
  rw [componentDim]

/-- Header size in bits $2 n' \ell_{\mathcal{H}}$ containing the $2n'$ row and column Merkle
roots of digest length $\ell_{\mathcal{H}}$ (`results.tex:10-12`). -/
def blockHeaderBits (ellH n' : ℕ) : ℝ :=
  2 * (ellH : ℝ) * (n' : ℝ)

/-- Unfolded definition lemma for `blockHeaderBits`. -/
theorem blockHeaderBits_def (ellH n' : ℕ) :
    blockHeaderBits ellH n' = 2 * (ellH : ℝ) * (n' : ℝ) := by
  rw [blockHeaderBits]

/-- Exact total bits $\ell_D$ downloaded by one light node sampling $s$ symbols with component rate
$R' = k' / n'$, digest length $\ell_{\mathcal{H}}$, and field size $q$ (`results.tex:16-17`). -/
def downloadedDataBits (ellH k' s q : ℕ) (R' : ℝ) : ℝ :=
  2 * (ellH : ℝ) * ((k' : ℝ) / R') +
    (s : ℝ) * ((Nat.ceil (Real.logb 2 (q : ℝ)) : ℝ) +
      (ellH : ℝ) * (Nat.ceil (Real.logb 2 ((k' : ℝ) / R')) : ℝ))

/-- Unfolded definition lemma for `downloadedDataBits`. -/
theorem downloadedDataBits_def (ellH k' s q : ℕ) (R' : ℝ) :
    downloadedDataBits ellH k' s q R' =
      2 * (ellH : ℝ) * ((k' : ℝ) / R') +
        (s : ℝ) * ((Nat.ceil (Real.logb 2 (q : ℝ)) : ℝ) +
          (ellH : ℝ) * (Nat.ceil (Real.logb 2 ((k' : ℝ) / R')) : ℝ)) := by
  rw [downloadedDataBits]

end Papers.arxiv_2201_08261

end
