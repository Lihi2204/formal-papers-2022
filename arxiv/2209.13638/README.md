# HARQ-Aided Terahertz Communications (`arXiv:2209.13638v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, exact outage probability formulas, high-SNR asymptotic
expansions, diversity combining gain, and full time diversity order results for Type-I HARQ and
HARQ with Chase combining (HARQ-CC) over combined $\alpha$-$\mu$ fading and stochastic pointing-error
terahertz (THz) channels.

## Formalization Notes

The notes below record statement discrepancies observed in the compiled LaTeX source of:

> Ziyang Song, Zheng Shi, Qingping Dou, Guanghua Yang, Yunfei Li, Shaodan Ma,
> *Outage Probability Analysis of HARQ-Aided Terahertz Communications*,
> `arXiv:2209.13638v1` (`thz-harq_202107042109.tex`,
> compiled lines 1–435).

All three items below are verified by compiling counterexamples and witnesses on the paper's channel
and envelope carriers in `Papers/arxiv-2209.13638/ErrataCounterexamples.lean`.

---

### 1. Extraneous `\hat{h}_f^{\alpha - \phi}` Denominator in Eq. (18) (`eqn:Parr`, L197)

- **Compiled source (`thz-harq_202107042109.tex`, L196–200)**:
  Eq. (18) (`eqn:Parr`) applies Parseval's Mellin-transform identity to Eq. (17) (`eqn:lapp`) and writes a
  scalar prefactor `\phi / (2 \hat{h}_f^{\alpha - \phi} \Gamma(\mu))` inside the `M`-fold product.
- **Note**: Substituting the single-round Mellin transforms Eq. (19) (`eqn:for`) and
  Eq. (20) (`eqn:for_2`) into the PDF prefactor `(\phi \mu^{\phi/\alpha}) / (S_0^\phi \hat{h}_f^\phi \Gamma(\mu))`
  combined with `(1/\alpha) (\mu / (S_0^\alpha \hat{h}_f^\alpha))^{-\phi/\alpha}` cancels all powers
  of `\hat{h}_f` and `S_0` and yields the exact `1/\alpha` Jacobian cancellation (`\alpha` appears in
  the `(1/s) (\dots)^{-s/\alpha}` scale only via `1` inside `d(x^\alpha)` / Parseval scaling, not
  `\hat{h}_f^{\alpha - \phi}`). Notice that Eq. (22) (`eqn:harq_ccc`, L227) later uses the
  corrected scalar prefactor `(\phi / (2 \Gamma(\mu)))^M` without `\hat{h}_f^{\alpha - \phi}`.
- **Lean repair & counterexample**:
  - `singleRoundSnrLaplace_eq_mellinBarnes` (`Papers/arxiv-2209.13638/ChaseCombiningMellin.lean`)
    proves the exact equality with prefactor `ϕ / (2 * Real.Gamma μ)`.
  - `eqnParr_spurious_hhat_counterexample` (`Papers/arxiv-2209.13638/ErrataCounterexamples.lean`)
    proves at valid positive channel parameters `α = 2, μ = 1, ϕ = 1, S_0 = 1, h_hat = 2, ρ = 1,`
    `h_l = 1, t = 1, c = 1/2` that `singleRoundSnrLaplace^M ≠ ((ϕ / (2 * h_hat^(α - ϕ) * Γ(μ))) * I_mb)^M`
    for every `M ≥ 1` (the printed RHS differs by a factor of `(1/2)^M`).

### 2. Extended Fox's $H$-Function Order Indices in Eq. (22) (`eqn:harq_ccc`, L227) and `eqn:res` (L333)

- **Compiled source (`thz-harq_202107042109.tex`, L217, L227, L333–336)**:
  Eq. (21) (`eqn:HF`) defines `H_{p,q}^{m,n}` using upper parameter list `(α_j, A_j, a_j)_{j=1..p}`
  and lower parameter list `(β_j, B_j, b_j)_{j=1..q}` with `0 ≤ n ≤ p` and `0 ≤ m ≤ q`. However,
  Eq. (22) (`eqn:harq_ccc`) and `eqn:res` write order `H_{0,1}^{1,2}` (`p = 0, q = 1, n = 2, m = 1`)
  together with two upper parameter tuples `((1 - ϕ, 1), (1 - μ, 1/α))` and two lower parameter
  tuples `((0, 1/2), (-ϕ, 1))`, which match `p = 2, q = 2, m = 1, n = 2` (`H_{2,2}^{1,2}`).
- **Note**: Evaluating Eq. (21) (`eqn:HF`) literally with `p = 0, q = 1` ignores all upper
  parameters (`∏_{j=1}^0` / `n = 2` truncated to empty) and drops the second lower denominator term
  `(-ϕ, 1)` (`Γ(1 + ϕ - s)`), producing a single-Gamma Mellin-Barnes integral rather than the
  integrand appearing in Eq. (18) (`eqn:Parr`) and lines L338–340.
- **Lean repair & counterexample**:
  - `harqCCFoxH` (`Papers/arxiv-2209.13638/ChaseCombining.lean`) uses the actual parameter counts
    `m = 1, n = 2, p = 2, q = 2` (`H_{2,2}^{1,2}`) matching the Mellin-Barnes integrand of
    Eq. (18) (`eqn:Parr`) and Appendix B (L338–340).
  - `harqCCFoxH_order_mismatch_counterexample` (`Papers/arxiv-2209.13638/ErrataCounterexamples.lean`)
    proves at `α = 2, μ = 1, ϕ = 1, c = 1/2, z = 1` that `harqCCFoxH 2 1 1 (1/2) 1 = π / 2`
    whereas the literal `H_{0,1}^{1,2}` integral equals `2 * exp(-1)` (and `π / 2 ≠ 2 * exp(-1)`
    since `π * exp 1 > 8 ≠ 4`).

### 3. Equal-Exponent Boundary `α * μ - ϕ = 0` Omitted in Eq. (11) (`eqn:asy I`, L141–147) and `eqn:cc_int` (L425–431)

- **Compiled source (`thz-harq_202107042109.tex`, L141–147, L159–164, L240–245, L425–431)**:
  The piecewise high-SNR asymptotic formulas Eq. (11) (`eqn:asy I`) and `eqn:cc_int` (as well
  as Eq. (13) (`eqn:d_I`) and Eq. (24) (`eqn:eta`)) consider only the strict cases `α * μ - ϕ > 0` and
  `α * μ - ϕ < 0`, omitting the boundary hyperplane `α * μ = ϕ`.
- **Note**: Along `α * μ = ϕ`, the upper branch prefactor evaluates `Γ((α * μ - ϕ)/α) = Γ(0)`
  (pole of the Gamma function), while the lower branch denominator contains `ϕ - α * μ = 0`. In
  addition, in Appendix B the two simple poles `s = ϕ` and `s = μ * α` coalesce into a double pole
  at `s = ϕ`, yielding an additional logarithmic factor `(log ρ)^M` in the exact high-SNR asymptotic.
- **Lean formalization & witness**:
  - The asymptotic and diversity-order theorems (`tendsto_typeIOutageProb_div_asymptotic`,
    `hasDiversityOrder_typeIOutageProb`, `tendsto_chaseCombiningOutageProb_div_asymptotic`,
    `hasDiversityOrder_chaseCombiningOutageProb`, `chaseCombiningGain_pos`,
    `chaseCombiningGain_lt_one`) explicitly take `α * μ - ϕ ≠ 0` (matching the source paper's two
    regimes).
  - `alphaMuPointingRealCdf_equal_exponent_boundary_witness`
    (`Papers/arxiv-2209.13638/ErrataCounterexamples.lean`) exhibits valid physical parameters
    `α = 2, μ = 1, ϕ = 2, S_0 = 1, h_hat = 1` where the envelope PDF integrates to `1` on `(0, ∞)`
    yet `(α * μ - ϕ) / α = 0` and `ϕ - α * μ = 0`.

## Source & Attribution

- **Title**: *Outage Probability Analysis of HARQ-Aided Terahertz Communications*
- **Author(s)**: Ziyang Song, Zheng Shi, Qingping Dou, Guanghua Yang, Yunfei Li, Shaodan Ma
- **Copyright**: Copyright © 2022 Ziyang Song, Zheng Shi, Qingping Dou, Guanghua Yang, Yunfei Li, Shaodan Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13638 (`arXiv:2209.13638v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, and theorems in `Papers/arxiv-2209.13638/` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly
inside `namespace Papers.arxiv_2209_13638`. The formalization covers every mathematical
definition, analytical formula, asymptotic result, and proof in Sections I–III and Appendices A–B of
`thz-harq_202107042109.tex` (up to `\end{document}`, line 435):

- **Explicit non-mathematical boundaries**: Section IV (`sec:NR`, Monte-Carlo numerical simulation
  plots in `FIG_1.eps` and `FIG_2.eps`) and the empirical formula for the molecular absorption
  coefficient $\kappa(f_1, T, \psi, p)$ (explicitly omitted in Section II, line 81 of the source
  paper as a reference to external work) are outside the analytical theorem scope.
- **Regularity & parameter conditions made explicit**:
  - `α * μ - ϕ ≠ 0`: matches the source paper's two regimes (`α * μ - ϕ > 0` and `α * μ - ϕ < 0`),
    avoiding the `Γ(0)` / `ϕ - α * μ = 0` boundary documented in `## Formalization Notes`.
  - Arbitrary contour abscissas `c ∈ (0, min ϕ (α * μ))` and `σ > 0`:
    `chaseCombiningOutageProb_eq_bromwichFoxH` and `singleRoundSnrLaplace_eq_harqCCFoxH` allow any
    Mellin–Barnes contour abscissa `c ∈ (0, min ϕ (α * μ))` and Bromwich abscissa `σ > 0` (the
    paper's equations Eqs. (16)–(18) (`eqn:lap`–`eqn:Parr`) informally reuse the symbol `α` for
    contour abscissas). Vertical contour $L^1$ integrability
    (`verticalIntegrable_singleRoundSnrLaplace_pow_div`) and `chaseCombiningOutageProb_eq_bromwichFoxH`
    hold for all `M ≥ 1` and all `α, μ, ϕ > 0`; `hasHalfPlaneDecay_singleRoundSnrLaplace_pow_div`
    separately establishes stronger `O(1 / (1 + ‖t‖)^2)` decay (`HasHalfPlaneDecay 0 0`) when
    `2 < min ϕ (α * μ) * M`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2209.13638.lean` | Package umbrella | Re-exports all 8 submodules below |
| `ChannelModel.lean` | Sec. II, Sec. III preamble (Eqs. (1)–(7), (11)–(13), (24)) | `thzPathGain`, `pointingZeta`, `pointingMaxFraction`, `equivBeamWidthSq`, `pointingShapeParam`, `alphaMuPointingPdf`, `alphaMuPointingCdf`, `alphaMuPointingRealCdf`, `instantaneousSnr`, `totalChaseSnr`, `typeIMutualInfo`, `chaseCombiningMutualInfo`, `outageProb`, `typeIAsymptoticOutage`, `chaseCombiningGain`, `HasDiversityOrder`, `diversityOrder`, `typeIDiversityOrder` |
| `EnvelopeDistribution.lean` | Sec. II PDF/CDF consistency & Sec. III fast-fading law | `integral_Ioc_alphaMuPointingPdf_eq_cdf`, `alphaMuPointingRealCdf_nat_eq_cdf`, `integral_Ioi_alphaMuPointingPdf_eq_one`, `alphaMuPointingMeasure`, `isProbabilityMeasure_alphaMuPointingMeasure`, `measureReal_Iio_alphaMuPointingMeasure`, `IsFastFadingHarqFamily` |
| `TypeIHarq.lean` | Sec. III-A & App. A (Eqs. (8)–(13), App. A `eqn:20`–`eqn:23`) | `typeIMutualInfo_lt_iff`, `typeIOutageProb_eq_pow_realCdf`, `typeIOutageProb_eq_pow_cdf`, `exists_typeIOutageProb_meanValue`, `tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg`, `tendsto_typeIOutageProb_div_asymptotic`, `hasDiversityOrder_typeIOutageProb`, `diversityOrder_typeIOutageProb` |
| `ChaseCombiningAlgebra.lean` | Sec. III-B.2 & App. B (Eq. (24), L259, App. B `eqn:res`, `eqn:cc_1`–`eqn:cc_int`) | `harqCCResidueCoeffB`, `harqCCResidueCoeffC`, `tendsto_harqCC_residue_phi`, `tendsto_harqCC_residue_mu_alpha`, `prod_add_rpow_eq_sum_bool`, `chaseCombiningExponent`, `chaseCombiningGain_pos`, `chaseCombiningGain_lt_one` |
| `ChaseCombiningAsymptotics.lean` | Sec. III-B.2 & App. B (Eqs. (23), (25)) | `simplexSet`, `integral_simplexSet_prod_rpow`, `alphaMuPointingSqPdf`, `map_sq_alphaMuPointingMeasure`, `tendsto_chaseCombiningOutageProb_div_asymptotic`, `hasDiversityOrder_chaseCombiningOutageProb`, `diversityOrder_chaseCombiningOutageProb` |
| `ChaseCombiningMellin.lean` | Sec. III-B.1 (Eqs. (15), (18)–(20)) | `singleRoundSnrLaplace`, `mellin_exp_neg_quad_eq`, `mellin_upperIncompleteGamma_rpow_eq`, `singleRoundSnrLaplace_eq_mellinBarnes`, `differentiableOn_singleRoundSnrLaplace` |
| `ChaseCombining.lean` | Sec. III-B.1 (Eqs. (14)–(17), (21)–(22)) | `chaseCombiningOutageProb_eq_totalChaseSnr`, `integral_cexp_neg_totalChaseSnr_eq_prod`, `extendedFoxH`, `harqCCFoxH`, `singleRoundSnrLaplace_eq_harqCCFoxH`, `hasHalfPlaneDecay_singleRoundSnrLaplace_pow_div`, `verticalIntegrable_singleRoundSnrLaplace_pow_div`, `chaseCombiningOutageProb_eq_bromwichFoxH` |
| `ErrataCounterexamples.lean` | Discrepancy witnesses for `## Formalization Notes` | `eqnParr_spurious_hhat_counterexample`, `harqCCFoxH_order_mismatch_counterexample`, `alphaMuPointingRealCdf_equal_exponent_boundary_witness` |

## Source Equation Coverage

- **System model & distribution (`Sec. II`)**: Eq. (1) (`eqn:channel_model`), Eq. (2) (`eqn:path gain`),
  pointing parameters (`pointingZeta`, `pointingMaxFraction`, `equivBeamWidthSq`, `pointingShapeParam`),
  Eq. (3) (`eqn:PDF`), Eq. (4) (`eqn:CDF`), unit integral normalization, and PDF-to-CDF FTC identity.
- **Type-I HARQ (`Sec. III-A`, `App. A`)**: Eq. (5) (`eqn:harq I`), Eq. (7) (`eqn:pout`), Eq. (8) (`eqn:pout_I2`),
  Eq. (9) (`eqn:pout_II`), Eq. (10) (`eqn:pout_III`), `eqn:Mean`, `eqn:23`, Eq. (11) (`eqn:asy I`),
  Eq. (12) (`eqn:div`), and Eq. (13) (`eqn:d_I`).
- **HARQ-CC (`Sec. III-B`, `App. B`)**: Eq. (6) (`eqn:harq cc`), Eq. (14) (`eqn:mgf`), Eq. (15) (`eqn:mgff`),
  Eq. (16) (`eqn:lap`), Eq. (17) (`eqn:lapp`), Eq. (19) (`eqn:for`), Eq. (20) (`eqn:for_2`), Eq. (18) (`eqn:Parr`)
  (repaired prefactor), Eq. (21) (`eqn:HF`), Eq. (22) (`eqn:harq_ccc`, repaired `H_{2,2}^{1,2}` order),
  `eqn:res`, `eqn:pt`, `eqn:cc_1`–`eqn:cc_int`, Eq. (23) (`eqn:asy cc`),
  Eq. (24) (`eqn:eta`), `η < 1` for `M ≥ 2`, and Eq. (25) (`eqn:div_2`).
