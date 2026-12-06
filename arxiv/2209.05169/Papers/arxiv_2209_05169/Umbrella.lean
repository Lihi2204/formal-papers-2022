module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.ShuffleSeries
public import Papers.arxiv_2209_05169.RationalBlocks
public import Papers.arxiv_2209_05169.IteratedVolterra
public import Papers.arxiv_2209_05169.LaplaceBorel
public import Papers.arxiv_2209_05169.FliessODEBridge
public import Papers.arxiv_2209_05169.ConsolidatedDiagrams
public import Papers.arxiv_2209_05169.DuffingHigherOrder
public import Papers.arxiv_2209_05169.WhiteNoiseResponse

/-!
# Formalization of Gowdridge, Dervilis, and Worden (`arXiv:2209.05169v1`)

This umbrella module re-exports the Lean 4 formalization of Tristan Gowdridge, Nikolaos
Dervilis, and Keith Worden, *"On the application of the generating series for nonlinear systems
with polynomial stiffness"* (`arXiv:2209.05169v1`), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2209.05169».Defs`: shared definitions on canonical `TauCeti.WordSeries`,
  `TauCeti.WordSeries.invOneSub`, `TauCeti.WordSeries.shuffleMul`, and
  `MeasureTheory.stationaryVolterraTerm` carriers.
- `Papers.«arxiv-2209.05169».ShuffleSeries`: formal noncommutative power series ring
  `TauCeti.WordSeries X R`, resolvents $(1 - a x_0)^{-1}$, and the commutative associative
  shuffle product $\shuffle$ (Section 2.1).
- `Papers.«arxiv-2209.05169».RationalBlocks`: multiple-pole reduction (Eqs. 30–32), simple-pole
  rational generating series blocks, Fliess's recursive shuffle formula (Section 4.1, Eq. 37
  `\label{eq:shuff_rec}`), and counterexamples to left placement of the resolvent factor.
- `Papers.«arxiv-2209.05169».IteratedVolterra`: iterated integrals over $[0, t]$, integration by
  parts and Fliess's shuffle-product theorem (Section 2.2, Theorem 2.1), $n$-fold repeated
  integration of polynomial-stiffness ODEs (Section 4, Eq. 22), and causal Volterra/Duhamel
  bridges (Section 2.3, Eqs. 9 & 11).
- `Papers.«arxiv-2209.05169».LaplaceBorel`: exponential-polynomial inverse Laplace-Borel kernels
  (Section 5, Eq. 46), all four Laplace-Borel transform entries of Table 1 (`\label{tab:lap bor}`),
  and causal iterated Volterra products (Eqs. 45 & 48).
- `Papers.«arxiv-2209.05169».FliessSeriesAnalysis`, `FliessResolventKernel`, and `FliessODEBridge`:
  exponential coefficient bounds, higher-order shuffle-power theorem, full Volterra series bridge
  (Eq. 10), resolvent-power Fliess integral kernels, Fliess's Rules 1–3, the Eq. 24 → Eq. 22
  analytic ODE bridge, and causal iterated Volterra block bridges (Eqs. 45–49).
- `Papers.«arxiv-2209.05169».ConsolidatedDiagrams`: non-dimensional scaling of the asymmetric
  Duffing oscillator (Section 3, Eqs. 2–3 & 12), Fourier ODE bridge (Eqs. 13–18), two-parameter
  consolidated perturbation expansion and balance (Eqs. 19–21), and Feynman tree diagram Rules 1–5
  with all 18 weighted diagrams from `figures/Figure_1.tex`.
- `Papers.«arxiv-2209.05169».PolyStiffnessSeries`, `DuffingAndNoise`, and `DuffingHigherOrder`:
  general polynomial-stiffness generating series recursion (Section 4, Eqs. 24–31), asymmetric
  Duffing generating series expansion (Section 4.2, Eqs. 38–44 & display tables), and Section 4
  discrepancy witnesses.
- `Papers.«arxiv-2209.05169».WhiteNoiseResponse`: Gaussian white noise ensemble-average recursion
  (Section 6, Eq. 51 `\label{eq:cond}`), odd-moment vanishing, first- and second-order asymmetric
  Duffing mean generating series (Eq. 53 `\label{eq:gwn_resp}`), and numerical parameter /
  Eqs. 53–54 discrepancy witnesses.
-/

public section

namespace Papers.arxiv_2209_05169

/-- End-to-end synthesis theorem connecting the non-dimensional asymmetric Duffing scaling
(Eq. 12), the quadratic generating-series denominator factorization (Eq. 39), Fliess's rational
block shuffle recursion (Eq. 37 `\label{eq:shuff_rec}`), the first-order Gaussian white noise
ensemble average (Eq. 53 `\label{eq:gwn_resp}`), and the Laplace-Borel kernel series identity
(Table 1, Row 3) on the two-letter alphabet `MultipleZeta.HoffmanLetter`. -/
theorem asymmetricDuffing_generatingSeries_pipeline
    {m c k k₂ k₃ y₀ y y' y'' x a₁ a₂ halfSigmaSq : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hy₀ : y₀ ≠ 0)
    (hode : m * y'' + c * y' + k * y + k₂ * y ^ 2 + k₃ * y ^ 3 = x)
    (hsum : a₁ + a₂ = -duffingScaledDamping m c k) (hprod : a₁ * a₂ = 1) :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let ω₀ := duffingNatFreq m k
    let a := duffingScaledDamping m c k
    let ε₁ := duffingScaledQuad k k₂ y₀
    let ε₂ := duffingScaledCubic k k₃ y₀
    (y'' / (ω₀ ^ 2 * y₀) + a * (y' / (ω₀ * y₀)) + y / y₀ +
        ε₁ * (y / y₀) ^ 2 + ε₂ * (y / y₀) ^ 3 = x / (k * y₀)) ∧
    (((1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℝ) -
        a₁ • TauCeti.WordSeries.X x₀) *
      ((1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℝ) -
        a₂ • TauCeti.WordSeries.X x₀) =
      1 + a • TauCeti.WordSeries.X x₀ + (TauCeti.WordSeries.X x₀) ^ 2) ∧
    ((-2 * ε₁) • whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (-4 * ε₁) • whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] =
      (-4 * ε₁ * halfSigmaSq) •
        generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂)]) ∧
    laplaceBorelSeries x₀ (laplaceBorelKernel a₁ 1) = resolvent a₁ x₀ := by
  refine ⟨asymmetricDuffing_scaling hm hk hy₀ hode,
    duffingQuadDenom_factor _ _ a₁ a₂ hsum hprod,
    whiteNoiseExpectation_duffing_firstOrder _ _ (by decide)
      a₁ a₂ (duffingScaledQuad k k₂ y₀) halfSigmaSq, ?_⟩
  simpa using laplaceBorelSeries_laplaceBorelKernel _ a₁ (le_refl 1)

end Papers.arxiv_2209_05169
