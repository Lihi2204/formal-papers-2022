module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Shared Process Carriers, Ratio Limits, and Spatial Derivative Limits

This module defines the shared mathematical carriers and foundational spatial-derivative and
extinction-convergence lemmas for Sections 2.2, 3, and 4 of Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`), including the monotone ratio limits $\mu_j$ and generating function
$\mathbf{M}(s)$, $\lambda_{\mathcal{S}}$-invariance predicates, finite-extinction conditioned
transition probabilities $\widetilde{P}_{ij}(t)$, and the Markov Q-process (MQP) transition
probabilities $\mathcal{Q}_{ij}(t)$, intensities $\lambda_j$, q-matrix $q_{ij}$, and limiting
distributions.

## Main declarations

- `Papers.«arxiv-2201.01941».mbpRatioLimit`, `Papers.«arxiv-2201.01941».mbpRatioPGFTime`,
  `Papers.«arxiv-2201.01941».mbpRatioPGF`, `Papers.«arxiv-2201.01941».mbpIntegralTransformCoeff`:
  monotone ratio limit $\mu_j$, time-dependent ratio generating function $\mathbf{M}_i(t; s)$,
  limiting generating function $\mathbf{M}(s)$, and power-series coefficients $m_j$ of
  $\mathcal{M}(s)$.
- `Papers.«arxiv-2201.01941».mbpStateDecayParam`,
  `Papers.«arxiv-2201.01941».IsLambdaInvariantMeasure`: decay parameter
  $\lambda_{\mathcal{S}} = |\ln \beta|$ and $\lambda$-invariant measure predicate on
  $\mathcal{S} = \{1, 2, \dots\}$.
- `Papers.«arxiv-2201.01941».mbpCondExtinctProb`, `Papers.«arxiv-2201.01941».mbpCondExtinctPGF`,
  `Papers.«arxiv-2201.01941».mbpYaglomProb`, `Papers.«arxiv-2201.01941».mbpYaglomPGF`:
  conditioned finite-extinction transition probabilities $\widetilde{P}_{ij}(t)$, generating
  functions $\mathcal{V}_i(t; s)$, and Yaglom limit distribution $\{\nu_j\}$ and $\mathcal{V}(s)$.
- `Papers.«arxiv-2201.01941».mqpTransitionProb`, `Papers.«arxiv-2201.01941».mqpTransitionMeasure`,
  `Papers.«arxiv-2201.01941».mqpIntensity`, `Papers.«arxiv-2201.01941».mqpInfinitesimalPGF`,
  `Papers.«arxiv-2201.01941».mqpReducedInfinitesimalPGF`, `Papers.«arxiv-2201.01941».mqpPGF`,
  `Papers.«arxiv-2201.01941».mqpSinglePGF`, `Papers.«arxiv-2201.01941».mqpQMatrix`:
  Markov Q-process transition functions $\mathcal{Q}_{ij}(t)$, transition measures, intensities
  $\lambda_j$, infinitesimal generating functions $g(s)$ and $h(s)$, generating functions
  $G_i(t; s)$ and $G(t; s)$, and infinitesimal generator $q_{ij}$.
- `Papers.«arxiv-2201.01941».IsRestrictiveMQP`, `Papers.«arxiv-2201.01941».IsExplosiveMQP`,
  `Papers.«arxiv-2201.01941».HasMQPLogCondition`, `Papers.«arxiv-2201.01941».IsMQPInvariantMeasure`,
  `Papers.«arxiv-2201.01941».IsMQPInvariantDist`, `Papers.«arxiv-2201.01941».mqpStationaryPGF`,
  `Papers.«arxiv-2201.01941».mqpStationaryDist`, `Papers.«arxiv-2201.01941».mqpExplosiveLimitCoeff`,
  `Papers.«arxiv-2201.01941».mqpExplosiveLimitPGF`, `Papers.«arxiv-2201.01941».mqpRatioLimit`,
  `Papers.«arxiv-2201.01941».mqpRatioLimitPGF`,
  `Papers.«arxiv-2201.01941».mqpExplosiveLimitMeasure`,
  `Papers.«arxiv-2201.01941».mqpExplosiveLimitCDF`: classification predicates, invariant-measure
  structures, and limiting generating functions and cumulative distribution for the MQP.
- `Papers.«arxiv-2201.01941».hasDerivAt_mbpPGF_right_eq_exp`,
  `Papers.«arxiv-2201.01941».mbpTransitionProb_one_one_eq`,
  `Papers.«arxiv-2201.01941».tendsto_mbpPGF_atTop`,
  `Papers.«arxiv-2201.01941».tendsto_mbpRemainder_atTop`,
  `Papers.«arxiv-2201.01941».hasDerivWithinAt_mbpPGF_right_extinctionProb`: foundational
  spatial-derivative and long-time extinction-convergence identities.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 2 (Eqs. (2.17)–(2.19)): `mbpRatioLimit`, `mbpRatioPGFTime`, `mbpRatioPGF`,
    `hasDerivAt_mbpPGF_right_eq_exp`, `mbpTransitionProb_one_one_eq`, `tendsto_mbpPGF_atTop`,
    `tendsto_mbpRemainder_atTop`, `hasDerivWithinAt_mbpPGF_right_extinctionProb`.
  - Section 3 (Eqs. (3.1)–(3.14)): `IsLambdaInvariantMeasure`, `mbpStateDecayParam`,
    `mbpCondExtinctProb`, `mbpCondExtinctPGF`, `mbpYaglomProb`, `mbpYaglomPGF`,
    `mbpIntegralTransformCoeff`.
  - Section 4 (Eqs. (4.1)–(4.27)): `mqpTransitionProb`, `mqpTransitionMeasure`, `mqpIntensity`,
    `mqpInfinitesimalPGF`, `mqpReducedInfinitesimalPGF`, `mqpPGF`, `mqpSinglePGF`, `mqpQMatrix`,
    `IsRestrictiveMQP`, `IsExplosiveMQP`, `HasMQPLogCondition`, `IsMQPInvariantMeasure`,
    `IsMQPInvariantDist`, `mqpStationaryPGF`, `mqpStationaryDist`, `mqpExplosiveLimitCoeff`,
    `mqpExplosiveLimitPGF`, `mqpRatioLimit`, `mqpRatioLimitPGF`, `mqpExplosiveLimitMeasure`,
    `mqpExplosiveLimitCDF`.

## Formalization notes

- In Eq. (4.6) (`mqpQMatrix`), the off-diagonal formula $\frac{j \lambda_{j - i + 1}}{j - i + 1}$
  applies for $j > i$; at $j = i - 1$ ($i \ge 2$) the single-death rate is
  $(i - 1) q^{-1} a_0 > 0$ (matching line 1078 of the proof), and for $j + 1 < i$ the rate is $0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Ratio limits, invariant measures, and conditioned finite-extinction carriers -/

section SectionTwoThreeCarriers

/-- Monotone ratio limit $\mu_j = \sup_{t > 0} \frac{P_{1j}(t)}{P_{11}(t)}$ for $j \ge 1$
(and $\mu_0 = 0$). -/
noncomputable def mbpRatioLimit (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    sSup ((fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) '' Ioi 0)

/-- Definitional unfolding of `mbpRatioLimit`. -/
theorem mbpRatioLimit_def (a : ℕ → ℝ) (j : ℕ) :
    mbpRatioLimit a j =
      if j = 0 then 0 else
        sSup ((fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) '' Ioi 0) := by
  rfl

@[simp, grind =]
theorem mbpRatioLimit_zero (a : ℕ → ℝ) : mbpRatioLimit a 0 = 0 := by rfl

theorem mbpRatioLimit_of_ne_zero (a : ℕ → ℝ) {j : ℕ} (hj : j ≠ 0) :
    mbpRatioLimit a j =
      sSup ((fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) '' Ioi 0) := by
  simp [mbpRatioLimit, hj]

/-- Time-dependent ratio generating function
$\mathbf{M}_i(t; s) = \sum_{j = 1}^\infty \frac{P_{ij}(t)}{P_{11}(t)} s^j$. -/
noncomputable def mbpRatioPGFTime (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) : ℝ :=
  ∑' j : ℕ, (if j = 0 then 0 else mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t) * s ^ j

/-- Definitional unfolding of `mbpRatioPGFTime`. -/
theorem mbpRatioPGFTime_def (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) :
    mbpRatioPGFTime a i t s =
      ∑' j : ℕ,
        (if j = 0 then 0 else mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t) * s ^ j := by
  rfl

@[simp]
theorem mbpRatioPGFTime_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mbpRatioPGFTime a i t 0 = 0 := by
  rw [mbpRatioPGFTime]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, zero_pow hj]

/-- Limiting ratio generating function $\mathbf{M}(s) = \sum_{j = 1}^\infty \mu_j s^j$. -/
noncomputable def mbpRatioPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mbpRatioLimit a j * s ^ j

/-- Definitional unfolding of `mbpRatioPGF`. -/
theorem mbpRatioPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mbpRatioPGF a s = ∑' j : ℕ, mbpRatioLimit a j * s ^ j := by rfl

@[simp]
theorem mbpRatioPGF_zero (a : ℕ → ℝ) : mbpRatioPGF a 0 = 0 := by
  rw [mbpRatioPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Power-series coefficients $m_j = \frac{\mathcal{M}^{(j)}(0)}{j!}$ ($j \ge 1$, $m_0 = 0$) of
the integral transform $\mathcal{M}(s) = \int_0^s \frac{dx}{f(x)}$. -/
noncomputable def mbpIntegralTransformCoeff (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else iteratedDeriv j (mbpIntegralTransform a) 0 / (j.factorial : ℝ)

/-- Definitional unfolding of `mbpIntegralTransformCoeff`. -/
theorem mbpIntegralTransformCoeff_def (a : ℕ → ℝ) (j : ℕ) :
    mbpIntegralTransformCoeff a j =
      if j = 0 then 0 else iteratedDeriv j (mbpIntegralTransform a) 0 / (j.factorial : ℝ) := by
  rfl

@[simp, grind =]
theorem mbpIntegralTransformCoeff_zero (a : ℕ → ℝ) : mbpIntegralTransformCoeff a 0 = 0 := by rfl

/-- State-space exponential decay rate $\lambda_{\mathcal{S}} = |\ln \beta|$ of a Markov branching
process. -/
noncomputable def mbpStateDecayParam (a : ℕ → ℝ) : ℝ :=
  |Real.log (mbpDecayBase a)|

/-- Definitional unfolding of `mbpStateDecayParam`. -/
theorem mbpStateDecayParam_def (a : ℕ → ℝ) :
    mbpStateDecayParam a = |Real.log (mbpDecayBase a)| := by rfl

/-- A non-trivial $\lambda$-invariant measure on $\mathcal{S} = \{1, 2, \dots\}$ for the MBP
transition semigroup $\{P_{ij}(t)\}$: $m_0 = 0$, $m_j \ge 0$ for all $j \ge 1$ with some $m_j > 0$,
and $e^{-\lambda t} m_j = \sum_{k = 1}^\infty m_k P_{kj}(t)$ for all $t \ge 0$ and $j \ge 1$. -/
def IsLambdaInvariantMeasure (a : ℕ → ℝ) (lam : ℝ) (m : ℕ → ℝ) : Prop :=
  m 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ m j) ∧ (∃ j ≥ 1, 0 < m j) ∧
    ∀ t ≥ 0, ∀ j ≥ 1,
      Summable (fun k : ℕ ↦ m k * mbpTransitionProb a k j t) ∧
        Real.exp (-lam * t) * m j = ∑' k : ℕ, m k * mbpTransitionProb a k j t

/-- Definitional unfolding of `IsLambdaInvariantMeasure`. -/
theorem isLambdaInvariantMeasure_def (a : ℕ → ℝ) (lam : ℝ) (m : ℕ → ℝ) :
    IsLambdaInvariantMeasure a lam m =
      (m 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ m j) ∧ (∃ j ≥ 1, 0 < m j) ∧
        ∀ t ≥ 0, ∀ j ≥ 1,
          Summable (fun k : ℕ ↦ m k * mbpTransitionProb a k j t) ∧
            Real.exp (-lam * t) * m j = ∑' k : ℕ, m k * mbpTransitionProb a k j t) := by rfl

@[simp, grind =]
theorem isLambdaInvariantMeasure_iff (a : ℕ → ℝ) (lam : ℝ) (m : ℕ → ℝ) :
    IsLambdaInvariantMeasure a lam m ↔
      m 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ m j) ∧ (∃ j ≥ 1, 0 < m j) ∧
        ∀ t ≥ 0, ∀ j ≥ 1,
          Summable (fun k : ℕ ↦ m k * mbpTransitionProb a k j t) ∧
            Real.exp (-lam * t) * m j = ∑' k : ℕ, m k * mbpTransitionProb a k j t := by rfl

/-- Conditioned finite-extinction transition probability
$\widetilde{P}_{ij}(t) = \mathbb{P}_i\{Z(t) = j \mid t < \mathcal{H} < \infty\} =
\frac{P_{ij}(t) q^j}{q^i - P_{i0}(t)}$ for $i, j \ge 1$ (and $0$ when $i = 0$ or $j = 0$). -/
noncomputable def mbpCondExtinctProb (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else
    mbpTransitionProb a i j t * mbpExtinctionProb a ^ j /
      (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t)

/-- Definitional unfolding of `mbpCondExtinctProb`. -/
theorem mbpCondExtinctProb_def (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) :
    mbpCondExtinctProb a i j t =
      if i = 0 ∨ j = 0 then 0 else
        mbpTransitionProb a i j t * mbpExtinctionProb a ^ j /
          (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) := by rfl

@[simp, grind =]
theorem mbpCondExtinctProb_zero_left (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    mbpCondExtinctProb a 0 j t = 0 := by simp [mbpCondExtinctProb]

@[simp, grind =]
theorem mbpCondExtinctProb_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mbpCondExtinctProb a i 0 t = 0 := by simp [mbpCondExtinctProb]

/-- Conditioned finite-extinction generating function
$\mathcal{V}_i(t; s) = \sum_{j = 1}^\infty \widetilde{P}_{ij}(t) s^j$. -/
noncomputable def mbpCondExtinctPGF (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) : ℝ :=
  ∑' j : ℕ, mbpCondExtinctProb a i j t * s ^ j

/-- Definitional unfolding of `mbpCondExtinctPGF`. -/
theorem mbpCondExtinctPGF_def (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) :
    mbpCondExtinctPGF a i t s = ∑' j : ℕ, mbpCondExtinctProb a i j t * s ^ j := by rfl

@[simp]
theorem mbpCondExtinctPGF_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mbpCondExtinctPGF a i t 0 = 0 := by
  rw [mbpCondExtinctPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Non-critical Yaglom limiting probability weights
$\nu_j = \frac{\mu_j q^j}{\mathbf{M}(q)}$ for $j \ge 1$ (with $\nu_0 = 0$). -/
noncomputable def mbpYaglomProb (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  mbpRatioLimit a j * mbpExtinctionProb a ^ j / mbpRatioPGF a (mbpExtinctionProb a)

/-- Definitional unfolding of `mbpYaglomProb`. -/
theorem mbpYaglomProb_def (a : ℕ → ℝ) (j : ℕ) :
    mbpYaglomProb a j =
      mbpRatioLimit a j * mbpExtinctionProb a ^ j / mbpRatioPGF a (mbpExtinctionProb a) := by
  rfl

@[simp, grind =]
theorem mbpYaglomProb_zero (a : ℕ → ℝ) : mbpYaglomProb a 0 = 0 := by simp [mbpYaglomProb]

/-- Non-critical Yaglom limiting generating function
$\mathcal{V}(s) = \frac{\mathbf{M}(qs)}{\mathbf{M}(q)}$. -/
noncomputable def mbpYaglomPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  mbpRatioPGF a (mbpExtinctionProb a * s) / mbpRatioPGF a (mbpExtinctionProb a)

/-- Definitional unfolding of `mbpYaglomPGF`. -/
theorem mbpYaglomPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mbpYaglomPGF a s =
      mbpRatioPGF a (mbpExtinctionProb a * s) / mbpRatioPGF a (mbpExtinctionProb a) := by rfl

@[simp]
theorem mbpYaglomPGF_zero (a : ℕ → ℝ) : mbpYaglomPGF a 0 = 0 := by simp [mbpYaglomPGF]

end SectionTwoThreeCarriers

/-! ### 2. Markov Q-process (MQP) carriers and ergodic structures -/

section SectionFourCarriers

/-- Markov Q-process transition probability
$\mathcal{Q}_{ij}(t) = \frac{j q^{j - i}}{i \beta^t} P_{ij}(t)$ for $i, j \ge 1$ (and $0$ when
$i = 0$ or $j = 0$), using integer exponentiation $q^{(j : \mathbb{Z}) - (i : \mathbb{Z})}$. -/
noncomputable def mqpTransitionProb (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else
    (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) /
      ((i : ℝ) * mbpDecayBase a ^ t) * mbpTransitionProb a i j t

/-- Definitional unfolding of `mqpTransitionProb`. -/
theorem mqpTransitionProb_def (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) :
    mqpTransitionProb a i j t =
      if i = 0 ∨ j = 0 then 0 else
        (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) /
          ((i : ℝ) * mbpDecayBase a ^ t) * mbpTransitionProb a i j t := by rfl

@[simp, grind =]
theorem mqpTransitionProb_zero_left (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    mqpTransitionProb a 0 j t = 0 := by simp [mqpTransitionProb]

@[simp, grind =]
theorem mqpTransitionProb_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mqpTransitionProb a i 0 t = 0 := by simp [mqpTransitionProb]

theorem mqpTransitionProb_of_pos (a : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (t : ℝ) :
    mqpTransitionProb a i j t =
      (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) /
        ((i : ℝ) * mbpDecayBase a ^ t) * mbpTransitionProb a i j t := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  simp [mqpTransitionProb, hi0, hj0]

/-- Canonical count measure on $\mathbb{N}$ associated to the Markov Q-process transition row
$\mathcal{Q}_{ij}(t)$. -/
noncomputable def mqpTransitionMeasure (a : ℕ → ℝ) (i : ℕ) (t : ℝ) : Measure ℕ :=
  Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (mqpTransitionProb a i j t) • Measure.dirac j)

/-- Definitional unfolding of `mqpTransitionMeasure`. -/
theorem mqpTransitionMeasure_def (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mqpTransitionMeasure a i t =
      Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (mqpTransitionProb a i j t) • Measure.dirac j) := by
  rfl

/-- Markov Q-process evolution intensities $\lambda_0 = 0$, $\lambda_1 = a_1 - \ln \beta$, and
$\lambda_j = j q^{j - 1} a_j$ for $j \ge 2$. -/
noncomputable def mqpIntensity (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then a 1 - Real.log (mbpDecayBase a) else
    (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * a j

/-- Definitional unfolding of `mqpIntensity`. -/
theorem mqpIntensity_def (a : ℕ → ℝ) (j : ℕ) :
    mqpIntensity a j =
      if j = 0 then 0 else if j = 1 then a 1 - Real.log (mbpDecayBase a) else
        (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * a j := by rfl

@[simp, grind =]
theorem mqpIntensity_zero (a : ℕ → ℝ) : mqpIntensity a 0 = 0 := by rfl

@[simp, grind =]
theorem mqpIntensity_one (a : ℕ → ℝ) :
    mqpIntensity a 1 = a 1 - Real.log (mbpDecayBase a) := by rfl

theorem mqpIntensity_of_ge_two (a : ℕ → ℝ) {j : ℕ} (hj : 2 ≤ j) :
    mqpIntensity a j = (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * a j := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  simp [mqpIntensity, hj0, hj1]

/-- Infinitesimal generating function $g(s) = \sum_{j = 1}^\infty \lambda_j s^j$ of the Markov
Q-process. -/
noncomputable def mqpInfinitesimalPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpIntensity a j * s ^ j

/-- Definitional unfolding of `mqpInfinitesimalPGF`. -/
theorem mqpInfinitesimalPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mqpInfinitesimalPGF a s = ∑' j : ℕ, mqpIntensity a j * s ^ j := by rfl

@[simp]
theorem mqpInfinitesimalPGF_zero (a : ℕ → ℝ) : mqpInfinitesimalPGF a 0 = 0 := by
  rw [mqpInfinitesimalPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Reduced infinitesimal generating function
$h(s) = f'(qs) - f'(q) = \sum_{j = 1}^\infty \lambda_j s^{j - 1}$ (satisfying $g(s) = s h(s)$ and
continuously extending $g(s) / s$ to $s = 0$). -/
noncomputable def mqpReducedInfinitesimalPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s) -
    mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)

/-- Definitional unfolding of `mqpReducedInfinitesimalPGF`. -/
theorem mqpReducedInfinitesimalPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mqpReducedInfinitesimalPGF a s =
      mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by rfl

@[simp]
theorem mqpReducedInfinitesimalPGF_one (a : ℕ → ℝ) :
    mqpReducedInfinitesimalPGF a 1 = 0 := by
  simp [mqpReducedInfinitesimalPGF]

/-- Generating function $G_i(t; s) = \sum_{j = 1}^\infty \mathcal{Q}_{ij}(t) s^j$ of the Markov
Q-process started at state $i$. -/
noncomputable def mqpPGF (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpTransitionProb a i j t * s ^ j

/-- Definitional unfolding of `mqpPGF`. -/
theorem mqpPGF_def (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) :
    mqpPGF a i t s = ∑' j : ℕ, mqpTransitionProb a i j t * s ^ j := by rfl

@[simp]
theorem mqpPGF_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) : mqpPGF a i t 0 = 0 := by
  rw [mqpPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Single-ancestor generating function $G(t; s) = G_1(t; s)$ of the Markov Q-process. -/
noncomputable def mqpSinglePGF (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  mqpPGF a 1 t s

/-- Definitional unfolding of `mqpSinglePGF`. -/
theorem mqpSinglePGF_def (a : ℕ → ℝ) (t s : ℝ) :
    mqpSinglePGF a t s = mqpPGF a 1 t s := by rfl

@[simp]
theorem mqpSinglePGF_zero_right (a : ℕ → ℝ) (t : ℝ) : mqpSinglePGF a t 0 = 0 := by
  simp [mqpSinglePGF]

/-- Infinitesimal generator (q-matrix) $q_{ij} = \mathcal{Q}'_{ij}(0^+)$ of the Markov Q-process
on $\mathcal{E} = \{1, 2, \dots\}$:
- $q_{ii} = i \lambda_1 + (i - 1) \ln \beta$,
- $q_{i, i - 1} = (i - 1) q^{-1} a_0$ for $i \ge 2$,
- $q_{ij} = \frac{j \lambda_{j - i + 1}}{j - i + 1}$ for $j > i$,
- $q_{ij} = 0$ for $1 \le j < i - 1$ (or when $i = 0$ or $j = 0$). -/
noncomputable def mqpQMatrix (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0
  else if j + 1 < i then 0
  else if j + 1 = i then ((i - 1 : ℕ) : ℝ) * (mbpExtinctionProb a)⁻¹ * a 0
  else if i = j then (i : ℝ) * mqpIntensity a 1 + ((i - 1 : ℕ) : ℝ) * Real.log (mbpDecayBase a)
  else (j : ℝ) * mqpIntensity a (j - i + 1) / ((j - i + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `mqpQMatrix`. -/
theorem mqpQMatrix_def (a : ℕ → ℝ) (i j : ℕ) :
    mqpQMatrix a i j =
      if i = 0 ∨ j = 0 then 0
      else if j + 1 < i then 0
      else if j + 1 = i then ((i - 1 : ℕ) : ℝ) * (mbpExtinctionProb a)⁻¹ * a 0
      else if i = j then (i : ℝ) * mqpIntensity a 1 + ((i - 1 : ℕ) : ℝ) * Real.log (mbpDecayBase a)
      else (j : ℝ) * mqpIntensity a (j - i + 1) / ((j - i + 1 : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem mqpQMatrix_zero_left (a : ℕ → ℝ) (j : ℕ) : mqpQMatrix a 0 j = 0 := by simp [mqpQMatrix]

@[simp, grind =]
theorem mqpQMatrix_zero_right (a : ℕ → ℝ) (i : ℕ) : mqpQMatrix a i 0 = 0 := by simp [mqpQMatrix]

theorem mqpQMatrix_diag (a : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    mqpQMatrix a i i =
      (i : ℝ) * mqpIntensity a 1 + ((i - 1 : ℕ) : ℝ) * Real.log (mbpDecayBase a) := by
  have hi0 : i ≠ 0 := by omega
  have h1 : ¬ i + 1 < i := by omega
  simp [mqpQMatrix, hi0, h1]

theorem mqpQMatrix_subdiag (a : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    mqpQMatrix a i (i - 1) = ((i - 1 : ℕ) : ℝ) * (mbpExtinctionProb a)⁻¹ * a 0 := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : i - 1 ≠ 0 := by omega
  have h2 : (i - 1) + 1 = i := by omega
  simp [mqpQMatrix, hi0, hj0, h2]

theorem mqpQMatrix_of_gt (a : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    mqpQMatrix a i j = (j : ℝ) * mqpIntensity a (j - i + 1) / ((j - i + 1 : ℕ) : ℝ) := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have h1 : ¬ j + 1 < i := by omega
  have h2 : j + 1 ≠ i := by omega
  have h3 : i ≠ j := by omega
  simp [mqpQMatrix, hi0, hj0, h1, h2, h3]

theorem mqpQMatrix_of_add_one_lt (a : ℕ → ℝ) {i j : ℕ} (hij : j + 1 < i) :
    mqpQMatrix a i j = 0 := by
  by_cases h0 : i = 0 ∨ j = 0
  · rcases h0 with rfl | rfl <;> simp
  · simp [mqpQMatrix, h0, hij]

/-- Restrictive classification of the Markov Q-process: $\beta = \exp(f'(q)) < 1$
(corresponding to non-critical MBP $a \ne 0$). -/
def IsRestrictiveMQP (a : ℕ → ℝ) : Prop :=
  mbpDecayBase a < 1

/-- Definitional unfolding of `IsRestrictiveMQP`. -/
theorem isRestrictiveMQP_def (a : ℕ → ℝ) : IsRestrictiveMQP a = (mbpDecayBase a < 1) := by rfl

@[simp, grind =]
theorem isRestrictiveMQP_iff (a : ℕ → ℝ) : IsRestrictiveMQP a ↔ mbpDecayBase a < 1 := by rfl

/-- Explosive classification of the Markov Q-process: $\beta = \exp(f'(q)) = 1$
(corresponding to critical MBP $a = 0$, where $\mathbb{E}_i W(t)$ diverges as $t \to +\infty$). -/
def IsExplosiveMQP (a : ℕ → ℝ) : Prop :=
  mbpDecayBase a = 1

/-- Definitional unfolding of `IsExplosiveMQP`. -/
theorem isExplosiveMQP_def (a : ℕ → ℝ) : IsExplosiveMQP a = (mbpDecayBase a = 1) := by rfl

@[simp, grind =]
theorem isExplosiveMQP_iff (a : ℕ → ℝ) : IsExplosiveMQP a ↔ mbpDecayBase a = 1 := by rfl

/-- Logarithmic moment condition $\sum_{j = 1}^\infty \lambda_j \ln j < \infty$ for the
restrictive Markov Q-process. -/
def HasMQPLogCondition (a : ℕ → ℝ) : Prop :=
  Summable (fun j : ℕ ↦ mqpIntensity a j * Real.log j)

/-- Definitional unfolding of `HasMQPLogCondition`. -/
theorem hasMQPLogCondition_def (a : ℕ → ℝ) :
    HasMQPLogCondition a = Summable (fun j : ℕ ↦ mqpIntensity a j * Real.log j) := by rfl

@[simp, grind =]
theorem hasMQPLogCondition_iff (a : ℕ → ℝ) :
    HasMQPLogCondition a ↔ Summable (fun j : ℕ ↦ mqpIntensity a j * Real.log j) := by rfl

/-- Stationary / invariant measure on $\mathcal{E} = \{1, 2, \dots\}$ for the Markov Q-process:
$u_0 = 0$, $u_j \ge 0$ for all $j \ge 1$, and $u_j = \sum_{i = 1}^\infty u_i \mathcal{Q}_{ij}(t)$
for all $t \ge 0$ and $j \ge 1$. -/
def IsMQPInvariantMeasure (a : ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ u j) ∧
    ∀ t ≥ 0, ∀ j ≥ 1,
      Summable (fun i : ℕ ↦ u i * mqpTransitionProb a i j t) ∧
        u j = ∑' i : ℕ, u i * mqpTransitionProb a i j t

/-- Definitional unfolding of `IsMQPInvariantMeasure`. -/
theorem isMQPInvariantMeasure_def (a : ℕ → ℝ) (u : ℕ → ℝ) :
    IsMQPInvariantMeasure a u =
      (u 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ u j) ∧
        ∀ t ≥ 0, ∀ j ≥ 1,
          Summable (fun i : ℕ ↦ u i * mqpTransitionProb a i j t) ∧
            u j = ∑' i : ℕ, u i * mqpTransitionProb a i j t) := by rfl

@[simp, grind =]
theorem isMQPInvariantMeasure_iff (a : ℕ → ℝ) (u : ℕ → ℝ) :
    IsMQPInvariantMeasure a u ↔
      u 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ u j) ∧
        ∀ t ≥ 0, ∀ j ≥ 1,
          Summable (fun i : ℕ ↦ u i * mqpTransitionProb a i j t) ∧
            u j = ∑' i : ℕ, u i * mqpTransitionProb a i j t := by rfl

/-- Invariant probability distribution on $\mathcal{E} = \{1, 2, \dots\}$ for the Markov
Q-process: `IsMQPInvariantMeasure a u` together with $\sum_{j = 1}^\infty u_j = 1$. -/
def IsMQPInvariantDist (a : ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  IsMQPInvariantMeasure a u ∧ HasSum u 1

/-- Definitional unfolding of `IsMQPInvariantDist`. -/
theorem isMQPInvariantDist_def (a : ℕ → ℝ) (u : ℕ → ℝ) :
    IsMQPInvariantDist a u = (IsMQPInvariantMeasure a u ∧ HasSum u 1) := by rfl

@[simp, grind =]
theorem isMQPInvariantDist_iff (a : ℕ → ℝ) (u : ℕ → ℝ) :
    IsMQPInvariantDist a u ↔ IsMQPInvariantMeasure a u ∧ HasSum u 1 := by rfl

/-- Limiting stationary generating function
$\mathcal{U}(s) = s \frac{|\ln \beta|}{f(qs)} \mathcal{A}(qs)$ of a restrictive Markov Q-process. -/
noncomputable def mqpStationaryPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  s * |Real.log (mbpDecayBase a)| / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
    mbpAsymptoticFactor a (mbpExtinctionProb a * s)

/-- Definitional unfolding of `mqpStationaryPGF`. -/
theorem mqpStationaryPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mqpStationaryPGF a s =
      s * |Real.log (mbpDecayBase a)| / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
        mbpAsymptoticFactor a (mbpExtinctionProb a * s) := by rfl

@[simp]
theorem mqpStationaryPGF_zero (a : ℕ → ℝ) : mqpStationaryPGF a 0 = 0 := by
  simp [mqpStationaryPGF]

/-- Stationary probability distribution weights
$u_j = j q^{j - 1} \mu_j \frac{|\ln \beta|}{a_0} \mathcal{A}(0)$ ($j \ge 1$, $u_0 = 0$) of a
restrictive Markov Q-process. -/
noncomputable def mqpStationaryDist (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j *
      (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0

/-- Definitional unfolding of `mqpStationaryDist`. -/
theorem mqpStationaryDist_def (a : ℕ → ℝ) (j : ℕ) :
    mqpStationaryDist a j =
      if j = 0 then 0 else
        (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j *
          (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0 := by rfl

@[simp, grind =]
theorem mqpStationaryDist_zero (a : ℕ → ℝ) : mqpStationaryDist a 0 = 0 := by rfl

/-- Explosive-regime invariant measure weights $\pi_j = \frac{j \mu_j}{a_0}$ ($j \ge 1$,
$\pi_0 = 0$) for the Markov Q-process. -/
noncomputable def mqpExplosiveLimitCoeff (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * mbpRatioLimit a j / a 0

/-- Definitional unfolding of `mqpExplosiveLimitCoeff`. -/
theorem mqpExplosiveLimitCoeff_def (a : ℕ → ℝ) (j : ℕ) :
    mqpExplosiveLimitCoeff a j = (j : ℝ) * mbpRatioLimit a j / a 0 := by rfl

@[simp, grind =]
theorem mqpExplosiveLimitCoeff_zero (a : ℕ → ℝ) : mqpExplosiveLimitCoeff a 0 = 0 := by
  simp [mqpExplosiveLimitCoeff]

/-- Explosive-regime limiting generating function
$\pi(s) = \sum_{j = 1}^\infty \pi_j s^j$. -/
noncomputable def mqpExplosiveLimitPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpExplosiveLimitCoeff a j * s ^ j

/-- Definitional unfolding of `mqpExplosiveLimitPGF`. -/
theorem mqpExplosiveLimitPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mqpExplosiveLimitPGF a s = ∑' j : ℕ, mqpExplosiveLimitCoeff a j * s ^ j := by rfl

@[simp]
theorem mqpExplosiveLimitPGF_zero (a : ℕ → ℝ) : mqpExplosiveLimitPGF a 0 = 0 := by
  rw [mqpExplosiveLimitPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- General Markov Q-process ratio limit weights
$\omega_j = j q^{j - 1} \mu_j$ ($j \ge 1$, $\omega_0 = 0$). -/
noncomputable def mqpRatioLimit (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j

/-- Definitional unfolding of `mqpRatioLimit`. -/
theorem mqpRatioLimit_def (a : ℕ → ℝ) (j : ℕ) :
    mqpRatioLimit a j =
      if j = 0 then 0 else (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j := by rfl

@[simp, grind =]
theorem mqpRatioLimit_zero (a : ℕ → ℝ) : mqpRatioLimit a 0 = 0 := by rfl

/-- Generating function $\sum_{j = 1}^\infty \omega_j s^j$ of the general MQP ratio limit
measure. -/
noncomputable def mqpRatioLimitPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpRatioLimit a j * s ^ j

/-- Definitional unfolding of `mqpRatioLimitPGF`. -/
theorem mqpRatioLimitPGF_def (a : ℕ → ℝ) (s : ℝ) :
    mqpRatioLimitPGF a s = ∑' j : ℕ, mqpRatioLimit a j * s ^ j := by rfl

@[simp]
theorem mqpRatioLimitPGF_zero (a : ℕ → ℝ) : mqpRatioLimitPGF a 0 = 0 := by
  rw [mqpRatioLimitPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Limiting probability measure on $\mathbb{R}_{\ge 0}$ in the explosive MQP scaling limit,
constructed via the Hausdorff–Bernstein–Widder measure of
$\theta \mapsto (1 + \theta^\nu)^{-(1 + 1/\nu)}$. -/
noncomputable def mqpExplosiveLimitMeasure (ν : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (fun θ : ℝ ↦ (1 + θ ^ ν) ^ (-(1 + 1 / ν)))

/-- Definitional unfolding of `mqpExplosiveLimitMeasure`. -/
theorem mqpExplosiveLimitMeasure_def (ν : ℝ) :
    mqpExplosiveLimitMeasure ν =
      TauCeti.bernsteinMeasure (fun θ : ℝ ↦ (1 + θ ^ ν) ^ (-(1 + 1 / ν))) := by rfl

/-- Canonical Stieltjes cumulative distribution function $G : \mathbb{R} \to \mathbb{R}$ of the
explosive MQP scaling limit `mqpExplosiveLimitMeasure ν` pushed forward to $\mathbb{R}$. -/
noncomputable def mqpExplosiveLimitCDF (ν : ℝ) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ))

/-- Definitional unfolding of `mqpExplosiveLimitCDF`. -/
theorem mqpExplosiveLimitCDF_def (ν : ℝ) :
    mqpExplosiveLimitCDF ν =
      ProbabilityTheory.cdf ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) := by rfl

end SectionFourCarriers

/-! ### 3. Shared spatial-derivative and extinction-limit lemmas -/

section SharedSpatialAndLimit

/-- Exponential representation of the spatial derivative on $[0, 1) \setminus \{q\}$:
for $t \ge 0$ and $s \in [0, 1) \setminus \{q\}$,
$\frac{\partial F}{\partial s}(t; s) = \exp(\int_0^t f'(F(\tau; s))\,d\tau)$. -/
theorem hasDerivAt_mbpPGF_right_eq_exp {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    HasDerivAt (fun u : ℝ ↦ mbpPGF a t u)
      (Real.exp (∫ τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a τ s))) s := by
  have har := ha.isMarkovBranchingRates
  have hs_Icc : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hs1.le⟩
  suffices hratio : mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s =
      Real.exp (∫ τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a τ s)) by
    rw [← hratio]
    exact hasDerivAt_mbpPGF_right ha ht hs0 hs1 hsq
  have htraj : ∀ τ ∈ Icc (0 : ℝ) t,
      mbpPGF a τ s ∈ Ico (0 : ℝ) 1 ∧ mbpPGF a τ s ≠ mbpExtinctionProb a := fun τ hτ ↦
    mbpPGF_mem_Ico_and_ne_extinctionProb ha hτ.1 hs0 hs1 hsq
  have hf_ne : ∀ τ ∈ Icc (0 : ℝ) t, mbpInfinitesimalPGF a (mbpPGF a τ s) ≠ 0 := fun τ hτ ↦
    mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har (htraj τ hτ).1.1 (htraj τ hτ).1.2
      (htraj τ hτ).2
  have hcont_f' : ContinuousOn (fun τ : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a τ s))
      (Icc 0 t) := by
    refine (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
      ((continuousOn_mbpPGF_Ici har hs_Icc).mono fun _ hτ ↦ hτ.1) fun τ hτ ↦ ?_
    have hm := (htraj τ hτ).1
    exact ⟨by linarith [hm.1], hm.2.le⟩
  have hcont_log : ContinuousOn (fun u : ℝ ↦ Real.log (mbpInfinitesimalPGF a (mbpPGF a u s)))
      (Icc 0 t) := by
    refine ContinuousOn.log ?_ fun τ hτ ↦ hf_ne τ hτ
    refine (continuousOn_mbpInfinitesimalPGF har).comp
      ((continuousOn_mbpPGF_Ici har hs_Icc).mono fun _ hτ ↦ hτ.1) fun τ hτ ↦ ?_
    have hm := (htraj τ hτ).1
    exact ⟨by linarith [hm.1], hm.2.le⟩
  have hderiv_log : ∀ τ ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.log (mbpInfinitesimalPGF a (mbpPGF a u s)))
        (mbpInfinitesimalPGFDeriv a (mbpPGF a τ s)) τ := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc (0 : ℝ) t := ⟨hτ.1.le, hτ.2.le⟩
    have hm := (htraj τ hτ_Icc).1
    have hf_deriv : HasDerivAt (mbpInfinitesimalPGF a)
        (mbpInfinitesimalPGFDeriv a (mbpPGF a τ s)) (mbpPGF a τ s) :=
      hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩)
    have hcomp_inner : HasDerivAt (mbpInfinitesimalPGF a ∘ fun u : ℝ ↦ mbpPGF a u s)
        (mbpInfinitesimalPGFDeriv a (mbpPGF a τ s) * mbpInfinitesimalPGF a (mbpPGF a τ s)) τ :=
      HasDerivAt.comp (h₂ := mbpInfinitesimalPGF a) τ hf_deriv (hasDerivAt_mbpPGF har hτ.1 hs_Icc)
    exact (hcomp_inner.log (hf_ne τ hτ_Icc)).congr_deriv
      (mul_div_cancel_right₀ _ (hf_ne τ hτ_Icc))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_log hderiv_log
    (hcont_f'.intervalIntegrable_of_Icc ht)
  rw [mbpPGF_zero_time] at hftc
  have ht_mem : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have hf_t_ne : mbpInfinitesimalPGF a (mbpPGF a t s) ≠ 0 := hf_ne t ht_mem
  have hf_0_ne : mbpInfinitesimalPGF a s ≠ 0 := by simpa [mbpPGF_zero_time] using hf_ne 0 h0_mem
  have hlog_eq : Real.log (|mbpInfinitesimalPGF a (mbpPGF a t s)| / |mbpInfinitesimalPGF a s|) =
      ∫ τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a τ s) := by
    rw [Real.log_div (abs_ne_zero.mpr hf_t_ne) (abs_ne_zero.mpr hf_0_ne),
      Real.log_abs, Real.log_abs, hftc]
  have habs_div : |mbpInfinitesimalPGF a (mbpPGF a t s)| / |mbpInfinitesimalPGF a s| =
      mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s := by
    rcases lt_or_gt_of_ne hsq with hlt | hgt
    · have hp1 := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hs0 hlt
      have hp2 := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨hs0, hs1.le⟩) (mbpPGF_lt_extinctionProb ha ht hs0 hlt)
      rw [abs_of_pos hp1, abs_of_pos hp2]
    · have hn1 := mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har hgt hs1
      have hn2 := mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har
        (extinctionProb_lt_mbpPGF ha ht hgt hs1) (mbpPGF_lt_one_of_lt_one ha ht hs0 hs1)
      rw [abs_of_neg hn1, abs_of_neg hn2, neg_div_neg_eq]
  rw [← habs_div, ← hlog_eq,
    Real.exp_log (div_pos (abs_pos.mpr hf_t_ne) (abs_pos.mpr hf_0_ne))]

/-- Return-probability derivative identity: for all $t \ge 0$,
$P_{11}(t) = \frac{f(F(t; 0))}{a_0}$. -/
theorem mbpTransitionProb_one_one_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t : ℝ}
    (ht : 0 ≤ t) :
    mbpTransitionProb a 1 1 t = mbpInfinitesimalPGF a (mbpPGF a t 0) / a 0 := by
  have har := ha.isMarkovBranchingRates
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
  have h1 := hasDerivAt_mbpPGF_right ha ht le_rfl zero_lt_one (mbpExtinctionProb_pos har).ne
  rw [mbpInfinitesimalPGF_zero] at h1
  have hana : AnalyticAt ℝ (TauCeti.Probability.pgf id (mbpSingleMeasure a t)) 0 :=
    TauCeti.Probability.analyticOnNhd_pgf (mbpSingleMeasure a t) 0 (by norm_num)
  have h2 : HasDerivAt (fun u : ℝ ↦ mbpPGF a t u) (mbpTransitionProb a 1 1 t) 0 := by
    have hd := hana.differentiableAt.hasDerivAt
    rw [TauCeti.Probability.deriv_pgf_zero] at hd
    simpa [mbpPGF_def, mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] using hd
  exact h2.unique h1

/-- Monotonicity of $t \mapsto F(t; s)$ on $[0, \infty)$ for $0 \le s \le q$. -/
theorem monotoneOn_mbpPGF_time_of_le_extinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs0 : 0 ≤ s) (hsq : s ≤ mbpExtinctionProb a) :
    MonotoneOn (fun t : ℝ ↦ mbpPGF a t s) (Ici 0) := by
  have har := ha.isMarkovBranchingRates
  have hs1 : s ≤ 1 := hsq.trans (mbpExtinctionProb_le_one har)
  have hs_Icc : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  rcases eq_or_lt_of_le hsq with rfl | hlt
  · intro t₁ ht₁ t₂ ht₂ _; simp [mbpPGF_mbpExtinctionProb ha ht₁, mbpPGF_mbpExtinctionProb ha ht₂]
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hasDerivWithinAt_mbpPGF_Ici har ht hs_Icc).continuousWithinAt)
      (fun t ht ↦ (hasDerivWithinAt_mbpPGF_Ici har (interior_subset ht) hs_Icc).mono
        interior_subset)
      (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := interior_subset ht
    exact (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
      (mbpPGF_nonneg har t ⟨hs0, hs1⟩) (mbpPGF_lt_extinctionProb ha ht0 hs0 hlt)).le

/-- Antitonicity of $t \mapsto F(t; s)$ on $[0, \infty)$ for $q \le s < 1$. -/
theorem antitoneOn_mbpPGF_time_of_ge_extinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hqs : mbpExtinctionProb a ≤ s) (hs1 : s < 1) :
    AntitoneOn (fun t : ℝ ↦ mbpPGF a t s) (Ici 0) := by
  have har := ha.isMarkovBranchingRates
  have hs0 : 0 ≤ s := (mbpExtinctionProb_pos har).le.trans hqs
  have hs_Icc : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hs1.le⟩
  rcases eq_or_lt_of_le hqs with rfl | hgt
  · intro t₁ ht₁ t₂ ht₂ _; simp [mbpPGF_mbpExtinctionProb ha ht₁, mbpPGF_mbpExtinctionProb ha ht₂]
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hasDerivWithinAt_mbpPGF_Ici har ht hs_Icc).continuousWithinAt)
      (fun t ht ↦ (hasDerivWithinAt_mbpPGF_Ici har (interior_subset ht) hs_Icc).mono
        interior_subset)
      (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := interior_subset ht
    exact (mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har
      (extinctionProb_lt_mbpPGF ha ht0 hgt hs1) (mbpPGF_lt_one_of_lt_one ha ht0 hs0 hs1)).le

/-- Convergence $F(t; s) \to q$ as $t \to +\infty$ for every $s \in [0, 1)$ under
`HasFiniteBranchingMean a`. -/
theorem tendsto_mbpPGF_atTop {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝 (mbpExtinctionProb a)) := by
  have har := ha.isMarkovBranchingRates
  let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_Ioo : ContinuousOn (mbpInfinitesimalPGF a) (Ioo (-1 : ℝ) 1) :=
      (continuousOn_mbpInfinitesimalPGF har).mono Ioo_subset_Icc_self
    have heq : U = Ioo (-1 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' {0}ᶜ := by
      ext x; simp only [U, mem_inter_iff, mem_Ioo, Set.mem_ofPred_eq, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
    rw [heq]; exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hIco_sub : Ico (0 : ℝ) 1 \ {mbpExtinctionProb a} ⊆ U := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], hx.1.2⟩,
      mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hx.1.1 hx.1.2 hx.2⟩
  have hcont_U : ContinuousOn (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) U :=
    continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
      (fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩)) (fun _ hx ↦ hx.2)
  rcases lt_trichotomy s (mbpExtinctionProb a) with hlt | rfl | hgt
  · have hmono : Monotone (fun t : ℝ ↦ mbpPGF a (max t 0) s) := fun t₁ t₂ h₁₂ ↦
      monotoneOn_mbpPGF_time_of_le_extinctionProb ha hs0 hlt.le (le_max_right t₁ 0)
        (le_max_right t₂ 0) (max_le_max_right 0 h₁₂)
    have hbdd : BddAbove (range fun t : ℝ ↦ mbpPGF a (max t 0) s) :=
      ⟨mbpExtinctionProb a, by
        rintro _ ⟨t, rfl⟩
        exact (mbpPGF_lt_extinctionProb ha (le_max_right t 0) hs0 hlt).le⟩
    set L : ℝ := ⨆ t : ℝ, mbpPGF a (max t 0) s
    have hlim_L : Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝 L) := by
      refine (tendsto_atTop_ciSup hmono hbdd).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
    have hs_le_L : s ≤ L := by
      have h0 := le_ciSup hbdd 0
      simpa [mbpPGF_zero_time] using h0
    have hL_le_q : L ≤ mbpExtinctionProb a :=
      ciSup_le fun t ↦ (mbpPGF_lt_extinctionProb ha (le_max_right t 0) hs0 hlt).le
    suffices hLq : L = mbpExtinctionProb a by rwa [← hLq]
    by_contra hne
    have hL_lt_q : L < mbpExtinctionProb a := lt_of_le_of_ne hL_le_q hne
    have hL_U : L ∈ U := hIco_sub
      ⟨⟨hs0.trans hs_le_L, hL_lt_q.trans_le (mbpExtinctionProb_le_one har)⟩, hL_lt_q.ne⟩
    have h_sL : uIcc s L ⊆ U := by
      rw [uIcc_of_le hs_le_L]; intro x hx
      exact hIco_sub ⟨⟨hs0.trans hx.1, (hx.2.trans_lt hL_lt_q).trans_le
        (mbpExtinctionProb_le_one har)⟩, (hx.2.trans_lt hL_lt_q).ne⟩
    have hprim : ContinuousAt (fun y : ℝ ↦ ∫ x in s..y, 1 / mbpInfinitesimalPGF a x) L :=
      (intervalIntegral.integral_hasDerivAt_right ((hcont_U.mono h_sL).intervalIntegrable)
        (hcont_U.stronglyMeasurableAtFilter hU_open _ hL_U)
        (hcont_U.continuousAt (hU_open.mem_nhds hL_U))).continuousAt
    have h_int_lim : Tendsto (fun t : ℝ ↦ ∫ x in s..(mbpPGF a t s), 1 / mbpInfinitesimalPGF a x)
        atTop (𝓝 (∫ x in s..L, 1 / mbpInfinitesimalPGF a x)) := hprim.tendsto.comp hlim_L
    have h_eq_id : (fun t : ℝ ↦ ∫ x in s..(mbpPGF a t s), 1 / mbpInfinitesimalPGF a x) =ᶠ[atTop]
        fun t : ℝ ↦ t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact integral_inv_mbpInfinitesimalPGF_eq ha ht hs0 hs1 hlt.ne
    have h_id_lim : Tendsto (fun t : ℝ ↦ t) atTop
        (𝓝 (∫ x in s..L, 1 / mbpInfinitesimalPGF a x)) := h_int_lim.congr' h_eq_id
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ h_id_lim
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (mbpPGF_mbpExtinctionProb ha ht).symm
  · have hanti : Antitone (fun t : ℝ ↦ mbpPGF a (max t 0) s) := fun t₁ t₂ h₁₂ ↦
      antitoneOn_mbpPGF_time_of_ge_extinctionProb ha hgt.le hs1 (le_max_right t₁ 0)
        (le_max_right t₂ 0) (max_le_max_right 0 h₁₂)
    have hbdd : BddBelow (range fun t : ℝ ↦ mbpPGF a (max t 0) s) :=
      ⟨mbpExtinctionProb a, by
        rintro _ ⟨t, rfl⟩
        exact (extinctionProb_lt_mbpPGF ha (le_max_right t 0) hgt hs1).le⟩
    set L : ℝ := ⨅ t : ℝ, mbpPGF a (max t 0) s
    have hlim_L : Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝 L) := by
      refine (tendsto_atTop_ciInf hanti hbdd).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
    have hL_le_s : L ≤ s := by
      have h0 := ciInf_le hbdd 0
      simpa [mbpPGF_zero_time] using h0
    have hq_le_L : mbpExtinctionProb a ≤ L :=
      le_ciInf fun t ↦ (extinctionProb_lt_mbpPGF ha (le_max_right t 0) hgt hs1).le
    suffices hLq : L = mbpExtinctionProb a by rwa [← hLq]
    by_contra hne
    have hq_lt_L : mbpExtinctionProb a < L := lt_of_le_of_ne hq_le_L (Ne.symm hne)
    have hL_U : L ∈ U := hIco_sub
      ⟨⟨(mbpExtinctionProb_pos har).le.trans hq_lt_L.le, hL_le_s.trans_lt hs1⟩, hq_lt_L.ne'⟩
    have h_sL : uIcc s L ⊆ U := by
      rw [uIcc_of_ge hL_le_s]; intro x hx
      exact hIco_sub ⟨⟨(mbpExtinctionProb_pos har).le.trans (hq_lt_L.le.trans hx.1),
        hx.2.trans_lt hs1⟩, (hq_lt_L.trans_le hx.1).ne'⟩
    have hprim : ContinuousAt (fun y : ℝ ↦ ∫ x in s..y, 1 / mbpInfinitesimalPGF a x) L :=
      (intervalIntegral.integral_hasDerivAt_right ((hcont_U.mono h_sL).intervalIntegrable)
        (hcont_U.stronglyMeasurableAtFilter hU_open _ hL_U)
        (hcont_U.continuousAt (hU_open.mem_nhds hL_U))).continuousAt
    have h_int_lim : Tendsto (fun t : ℝ ↦ ∫ x in s..(mbpPGF a t s), 1 / mbpInfinitesimalPGF a x)
        atTop (𝓝 (∫ x in s..L, 1 / mbpInfinitesimalPGF a x)) := hprim.tendsto.comp hlim_L
    have h_eq_id : (fun t : ℝ ↦ ∫ x in s..(mbpPGF a t s), 1 / mbpInfinitesimalPGF a x) =ᶠ[atTop]
        fun t : ℝ ↦ t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact integral_inv_mbpInfinitesimalPGF_eq ha ht hs0 hs1 hgt.ne'
    have h_id_lim : Tendsto (fun t : ℝ ↦ t) atTop
        (𝓝 (∫ x in s..L, 1 / mbpInfinitesimalPGF a x)) := h_int_lim.congr' h_eq_id
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ h_id_lim

/-- Convergence $R(t; s) = q - F(t; s) \to 0$ as $t \to +\infty$ for every $s \in [0, 1)$. -/
theorem tendsto_mbpRemainder_atTop {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpRemainder a t s) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := mbpExtinctionProb a)).sub (tendsto_mbpPGF_atTop ha hs0 hs1)
  rw [sub_self] at h; simp_rw [mbpRemainder_def]; exact h

/-- Left-hand spatial derivative at the extinction root $q$: for every $t \ge 0$,
$\partial_s F(t; q^-) = \beta^t = \exp(t f'(q))$. -/
theorem hasDerivWithinAt_mbpPGF_right_extinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpPGF a t u) (mbpDecayBase a ^ t)
      (Icc (0 : ℝ) (mbpExtinctionProb a)) (mbpExtinctionProb a) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
  have hcont_F : ContinuousOn (fun u : ℝ ↦ mbpPGF a t u) (Icc 0 q) := by
    have hc : ContinuousOn (TauCeti.Probability.pgf id (mbpSingleMeasure a t)) (Icc (-1) 1) :=
      ProbabilityTheory.continuousOn_pgf_Icc (mbpSingleMeasure a t)
    simpa [mbpPGF_def] using hc.mono (Icc_subset_Icc (by norm_num) hq1)
  let g : ℝ → ℝ := fun u ↦
    Real.exp (∫ τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a τ u))
  have hg_q : g q = mbpDecayBase a ^ t := by
    have hcongr : ∀ τ ∈ uIoc (0 : ℝ) t,
        mbpInfinitesimalPGFDeriv a (mbpPGF a τ q) = mbpInfinitesimalPGFDeriv a q := fun τ hτ ↦ by
      rw [uIoc_of_le ht] at hτ
      rw [mbpPGF_mbpExtinctionProb ha hτ.1.le]
    dsimp only [g]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mbpDecayBase_def,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hcont_g : ContinuousOn g (Icc 0 q) := by
    intro u hu
    rw [ContinuousWithinAt]
    refine (Real.continuous_exp.tendsto _).comp ?_
    let M : ℝ := ∑' j : ℕ, |(j : ℝ) * a j|
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ M) ?_ ?_
      (Continuous.intervalIntegrable (continuous_const : Continuous fun _ : ℝ ↦ M) 0 t) ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv_Icc : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2.trans hq1⟩
      have hc : ContinuousOn (fun τ : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a τ v))
          (Icc 0 t) := by
        refine (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
          ((continuousOn_mbpPGF_Ici har hv_Icc).mono fun _ hτ ↦ hτ.1) fun τ hτ ↦ ?_
        exact ⟨by linarith [mbpPGF_nonneg har τ ⟨hv.1, hv.2.trans hq1⟩],
          mbpPGF_le_one har τ ⟨hv.1, hv.2.trans hq1⟩⟩
      exact (hc.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with v hv
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hF_mem : mbpPGF a τ v ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [mbpPGF_nonneg har τ ⟨hv.1, hv.2.trans hq1⟩],
          mbpPGF_le_one har τ ⟨hv.1, hv.2.trans hq1⟩⟩
      have hsz := summable_mbpInfinitesimalPGFDeriv ha (abs_le.mpr hF_mem)
      rw [mbpInfinitesimalPGFDeriv_apply]
      refine (norm_tsum_le_tsum_norm hsz.norm).trans
        (hsz.norm.tsum_le_tsum (fun j ↦ ?_) ha.summable_abs_mul)
      rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hF_mem))
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have : IsFiniteMeasure (mbpSingleMeasure a τ) := isFiniteMeasure_mbpSingleMeasure har τ
      have hcont_τ : ContinuousOn (fun v : ℝ ↦ mbpPGF a τ v) (Icc 0 q) := by
        have hc := ProbabilityTheory.continuousOn_pgf_Icc (mbpSingleMeasure a τ)
        simpa [mbpPGF_def] using hc.mono (Icc_subset_Icc (by norm_num) hq1)
      have hF_within : Tendsto (fun v : ℝ ↦ mbpPGF a τ v) (𝓝[Icc 0 q] u)
          (𝓝[Icc (-1 : ℝ) 1] (mbpPGF a τ u)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcont_τ u hu)
          (Filter.mem_of_superset self_mem_nhdsWithin fun v hv ↦
            ⟨by linarith [mbpPGF_nonneg har τ ⟨hv.1, hv.2.trans hq1⟩],
              mbpPGF_le_one har τ ⟨hv.1, hv.2.trans hq1⟩⟩)
      have hu_mem : mbpPGF a τ u ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [mbpPGF_nonneg har τ ⟨hu.1, hu.2.trans hq1⟩],
          mbpPGF_le_one har τ ⟨hu.1, hu.2.trans hq1⟩⟩
      exact ((continuousOn_mbpInfinitesimalPGFDeriv ha (mbpPGF a τ u) hu_mem).tendsto).comp
        hF_within
  rw [← hg_q]
  exact TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont_F hcont_g
    (fun v hv ↦ hasDerivAt_mbpPGF_right_eq_exp ha ht hv.1.le (hv.2.trans_le hq1) hv.2.ne)
    ⟨hq0.le, le_rfl⟩

end SharedSpatialAndLimit

end Papers.arxiv_2201_01941
