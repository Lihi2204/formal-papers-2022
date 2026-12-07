# `arxiv-2212.11543`: Transmitter Selection for Secrecy in Frequency-Selective Fading with Multiple Eavesdroppers and Wireless Backhaul Links

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Shashi Bhushan Kotwal, Chinmoy Kundu, Sudhakar Modem, and Mark F. Flanagan,
> *Transmitter Selection for Secrecy in Frequency-Selective Fading with Multiple Eavesdroppers and
> Wireless Backhaul Links*, `arXiv:2212.11543v1` (2022).

## Scope & Overview

This package formalizes all analytical definitions, exact closed-form distributions, secrecy outage
probability (SOP) formulas, ergodic secrecy rate (ESR) formulas, high-SNR approximations,
asymptotic limits, secrecy diversity orders, and asymptotic ESR slopes from Sections II–VI of
`arXiv:2212.11543v1` on canonical measure-theoretic probability carriers (`Mathlib`, `TauCeti`,
and `PaperLib`). Section VII of the paper consists of numerical and Monte Carlo simulation plots
illustrating these analytical expressions, and Section VIII summarizes the qualitative conclusions
whose exact mathematical counterparts are formally proved here (specifically, the asymptotic SOP
floors `(1 - ζ)^K` vs. `1 - ζ`, secrecy diversity order `K M_D`, and high-SNR ESR slopes
`1 - (1 - ζ)^K` vs. `ζ`, all independent of the number of eavesdroppers `N`).

Five minor repairable discrepancies in printed equations of `main.tex`
are documented in [Formalization Notes](#formalization-notes), confirmed by formal counterexamples in
`Papers/arxiv_2212_11543/ErrataCounterexamples.lean`, and repaired with complete proofs of all
downstream results.

## Source & Attribution

- **Title**: *Transmitter Selection for Secrecy in Frequency-Selective Fading with Multiple Eavesdroppers and Wireless Backhaul Links*
- **Author(s)**: Shashi Bhushan Kotwal, Chinmoy Kundu, Sudhakar Modem, Mark F. Flanagan
- **Copyright**: Copyright © 2022 Shashi Bhushan Kotwal, Chinmoy Kundu, Sudhakar Modem, Mark F. Flanagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11543 (`arXiv:2212.11543v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2212_11543` across the concrete leaf
modules in [`Papers/arxiv_2212_11543/`](Papers/arxiv_2212_11543/):

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`SystemModel.lean`](Papers/arxiv_2212_11543/SystemModel.lean) | Sec. II, Eqs. (1)–(7) | `CanonicalCSCGSpace`, `canonicalCSCGMeasure`, `destSNR`, `eaveLinkSNR`, `eaveSNR`, `backhaulInd`, `hasLaw_cscg_norm_sq_gammaMeasure`, `cdf_gammaMeasure_nat`, `maxGammaPDFReal`, `hasLaw_max_gammaMeasure`, `cdf_one_add_div_one_add`, `cdf_div_of_indepFun`, `secrecyRate`, `sop`, `esr`, `sop_eq_cdf`, `esr_eq_integral_one_sub_cdf`, `hasLaw_mul_bernoulli_atomMixture`, `cdf_mul_bernoulli_atomMixture`, `hasLaw_and_indepFun_eval_selector` |
| [`CombinatoricsAndIntegrals.lean`](Papers/arxiv_2212_11543/CombinatoricsAndIntegrals.lean) | Secs. III–VI integral & algebraic toolkit (Eqs. (13)–(14), (45), partial fractions, incomplete Gamma) | `MDTriple`, `OSTerm`, `OSHighTerm`, `pow_sum_fin`, `pow_sum_mdTriple`, `pow_sum_mdTriple_nested`, `integral_Ioi_one_pow_div_add_pow`, `pfCoeffZero`, `pfCoeffProd`, `activePoleVals`, `repeatedPoleVals`, `uniquePoleVals`, `uniquePoleIndices`, `erlangTail_upper_bound`, `erlangTail_lower_bound` |
| [`SOPKA.lean`](Papers/arxiv_2212_11543/SOPKA.lean) | Sec. III (KA SOP: SS & OS exact, asymptotic, perfect-backhaul asymptotics, diversity order), Eqs. (8)–(22) | `hatGammaD`, `cdf_hatGammaD_canonical`, `ssKASecrecySNR`, `upsilonSSKA`, `ssKAExactCDF`, `cdf_ssKASecrecySNR_eq`, `sop_ssKA_eq`, `erlangMixture_eq_one_sub_add_tail`, `tendsto_sop_ssKA_atTop`, `ssKAPerfectAsympConst`, `tendsto_scaled_sop_ssKA_perfect`, `tendsto_secrecyDiversityOrder_ssKA`, `osKASecrecySNR`, `osKAExactCDF`, `cdf_osKASecrecySNR_eq`, `sop_osKA_eq`, `tendsto_sop_osKA_atTop`, `osKAPerfectAsympConst`, `tendsto_scaled_sop_osKA_perfect`, `tendsto_secrecyDiversityOrder_osKA` |
| [`SOPKU.lean`](Papers/arxiv_2212_11543/SOPKU.lean) | Sec. IV (KU SOP: general mixture, SS & OS exact, asymptotic, KA vs. KU comparison), Eqs. (23)–(28) | `cdf_ku_mixture`, `ssKUSecrecySNR`, `ssKUExactCDF`, `cdf_ssKUSecrecySNR_eq`, `sop_ssKU_eq`, `tendsto_sop_ssKU_atTop`, `osKUSecrecySNR`, `osKUExactCDF`, `cdf_osKUSecrecySNR_eq`, `sop_osKU_eq`, `tendsto_sop_osKU_atTop`, `asymp_sop_ka_lt_ku` |
| [`ESRSS.lean`](Papers/arxiv_2212_11543/ESRSS.lean) | Secs. V.A–B & VI.A–B (SS ESR in KA & KU: exact, high-SNR, asymptotic, ESR slopes), Eqs. (29)–(42), (63)–(66) | `ssKAI0`, `ssKAI1`, `ssKAExactESR`, `esr_ssKA_eq`, `ssKAHighSNRCDF`, `cdf_ssKAHighSNRSNR_eq`, `ssKAHighSNRESR`, `esr_ssKA_highSNR_eq`, `ssKAAsympESR`, `tendsto_ssKA_highSNR_sub_asymp`, `ssKAAsympESR_slope_formula`, `tendsto_ssKAAsympESR_slope`, `tendsto_ssKAHighSNRESR_slope`, `tendsto_esr_slope_ssKA`, `ssKUExactESR`, `esr_ssKU_eq`, `cdf_ssKUHighSNRSNR_eq`, `esr_ssKU_highSNR_eq`, `tendsto_ssKU_highSNR_sub_asymp`, `tendsto_ssKUHighSNRESR_slope`, `tendsto_esr_slope_ssKU` |
| [`ESROS.lean`](Papers/arxiv_2212_11543/ESROS.lean) | Secs. V.C–D & VI.C–D (OS ESR in KA & KU: exact, high-SNR, asymptotic, ESR slopes), Eqs. (43)–(62), (67)–(70) | `upsilonOSKA`, `osKAExpandedCDF`, `osKAExpandedCDF_eq_osKAExactCDF`, `osKAI0`, `osKAI1`, `osKAExactESR`, `esr_osKA_eq`, `osKAHighSNRCDF`, `cdf_osKAHighSNRSNR_eq`, `osKAHighSNRESR`, `esr_osKA_highSNR_eq`, `osKAAsympESR`, `tendsto_osKA_highSNR_sub_asymp`, `tendsto_esr_slope_osKA`, `tendsto_osKAHighSNRESR_slope`, `tendsto_osKAAsympESR_slope`, `osKUExactESR`, `esr_osKU_eq`, `cdf_osKUHighSNRSNR_eq`, `esr_osKU_highSNR_eq`, `tendsto_osKU_highSNR_sub_asymp`, `tendsto_osKUHighSNRESR_slope`, `tendsto_osKUAsympESR_slope`, `tendsto_esr_slope_osKU` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2212_11543/ErrataCounterexamples.lean) | Formal counterexamples for 5 printed discrepancies in `main.tex` | `erratum_eq12_upsilon_mismatch`, `erratum_eq12_sop_mismatch`, `erratum_eq16_cdf_mismatch_zeta_half`, `erratum_eq16_cdf_mismatch_MD_two`, `erratum_eq24_const_mismatch`, `erratum_eq45_integral_mismatch`, `erratum_eq63_asymp_limit_mismatch` |

## Key Formalized Results

1. **Channel model & unified CDF-to-SOP/ESR framework (`SystemModel.lean`):**
   - For CSCG multipath vectors `h_D^{(k)} ∈ ℂ^{M_D}` and `h_E^{(k,n)} ∈ ℂ^{M_E}` modeled via
     `TauCeti.Probability.properComplexGaussianMeasure`, the scaled squared norms follow
     `ProbabilityTheory.gammaMeasure M (1 / λ)` with Erlang CDF (`hasLaw_cscg_norm_sq_gammaMeasure`,
     `cdf_gammaMeasure_nat`).
   - The worst-case non-colluding eavesdropper SNR `max_{n} γ_E^{(k,n)}` has explicit density
     `maxGammaPDFReal` (`hasLaw_max_gammaMeasure`).
   - Both `sop` and `esr` reduce directly to the secrecy-SNR CDF (`sop_eq_cdf`,
     `esr_eq_integral_one_sub_cdf`), and Bernoulli backhaul modulation induces a zero-atom mixture
     via `MeasureTheory.Measure.atomMixture` (`hasLaw_mul_bernoulli_atomMixture`,
     `cdf_mul_bernoulli_atomMixture`).
2. **Secrecy outage probability & diversity order (`SOPKA.lean`, `SOPKU.lean`):**
   - Exact closed-form SOP formulas for SS and OS in KA (`sop_ssKA_eq`, `sop_osKA_eq`) and KU
     (`sop_ssKU_eq`, `sop_osKU_eq`).
   - High-SNR SOP floors: as `λ_D → ∞`, both SS and OS converge to `(1 - ζ)^K` in KA
     (`tendsto_sop_ssKA_atTop`, `tendsto_sop_osKA_atTop`) and to `1 - ζ` in KU
     (`tendsto_sop_ssKU_atTop`, `tendsto_sop_osKU_atTop`), with strict KA improvement for `K ≥ 2`
     and `0 < ζ < 1` (`asymp_sop_ka_lt_ku`).
   - When `ζ = 1`, both SS and OS satisfy `λ_D^{K M_D} P_out → C > 0`
     (`tendsto_scaled_sop_ssKA_perfect`, `tendsto_scaled_sop_osKA_perfect`) and achieve identical
     secrecy diversity order `d = K M_D` (`tendsto_secrecyDiversityOrder_ssKA`,
     `tendsto_secrecyDiversityOrder_osKA`).
3. **Ergodic secrecy rate & high-SNR slopes (`ESRSS.lean`, `ESROS.lean`):**
   - Exact closed-form ESR expressions via upper incomplete Gamma functions (`esr_ssKA_eq`,
     `esr_ssKU_eq`, `esr_osKA_eq`, `esr_osKU_eq`) and high-SNR rational-integral ESR expressions
     (`esr_ssKA_highSNR_eq`, `esr_ssKU_highSNR_eq`, `esr_osKA_highSNR_eq`, `esr_osKU_highSNR_eq`).
   - Asymptotic equivalence `C_erg^{HSNR} - C_erg^∞ → 0` as `λ_D → ∞` for all four configurations
     (`tendsto_ssKA_highSNR_sub_asymp`, `tendsto_ssKU_highSNR_sub_asymp`,
     `tendsto_osKA_highSNR_sub_asymp`, `tendsto_osKU_highSNR_sub_asymp`).
   - Exact high-SNR ESR slopes `C_erg / log_2(λ_D)` converge to `1 - (1 - ζ)^K` in KA
     (`tendsto_esr_slope_ssKA`, `tendsto_esr_slope_osKA`) and to `ζ` in KU
     (`tendsto_esr_slope_ssKU`, `tendsto_esr_slope_osKU`), independent of `N`, `M_D`, and `M_E`.

## Formalization Notes

**Source paper:** Shashi Bhushan Kotwal, Chinmoy Kundu, Sudhakar Modem, and Mark F. Flanagan,
*Transmitter Selection for Secrecy in Frequency-Selective Fading with Multiple Eavesdroppers and
Wireless Backhaul Links*, `arXiv:2212.11543v1` (`main.tex`).

During formalization, five minor repairable mathematical discrepancies were identified in compiled
equations of `main.tex`. Each discrepancy is confirmed by a compiled
counterexample theorem in `Papers/arxiv_2212_11543/ErrataCounterexamples.lean` (proved under
standard Lean axioms only), and each repaired formula and all downstream results are proved in full
in `SOPKA.lean`, `SOPKU.lean`, `CombinatoricsAndIntegrals.lean`, `ESRSS.lean`, and `ESROS.lean`.

---

### 1. Omitted factorial in `\Upsilon` for the exact SS KA CDF

- **Location:** `main.tex:300` (compiled Eq. (12), `main.tex:297–301`), inherited in Eq. (11) (`main.tex:292`), Eq. (25) (`main.tex:430`), Eq. (29) (`main.tex:482`), and Eq. (63) (`main.tex:742`).
- **Printed statement:** The denominator of `\Upsilon` prints
  `\prod_{i=1}^{n} m_E^{(i)}` without factorials (and divides by `0` whenever some `m_E^{(i)} = 0`).
- **Correction:** The expansion of `\big(\sum_{m_E=0}^{M_E-1} \frac{1}{m_E!} (y/\lambda_E)^{m_E}\big)^n` produces `\prod_{i=1}^{n} m_E^{(i)}!` in the denominator (consistent with the OS formula in Eq. (21) at `main.tex:383` and the high-SNR SS formula in Eq. (36) at `main.tex:525`).
- **Formal counterexamples (standard Lean axioms):**
  - `Papers.arxiv_2212_11543.erratum_eq12_upsilon_mismatch` (at `k = 1, N = 2, M_D = 1, M_E = 4, \lambda_D = \lambda_E = 1, n = 1, m_E^{(1)} = 3`, where all denominator factors are nonzero).
  - `Papers.arxiv_2212_11543.erratum_eq12_sop_mismatch` (exact SOP on `CanonicalCSCGSpace` at `K = 1, N = 2, M_D = 1, M_E = 4, \zeta = 1, \lambda_D = \lambda_E = 1, R_{\mathrm{th}} = 1` differs from the printed formula by `(11 / 2048) e^{-1} > 0`).
- **Repaired formalization:** `upsilonSSKA`, `ssKAExactCDF`, `cdf_ssKASecrecySNR_eq`, `sop_ssKA_eq` (`SOPKA.lean`), `ssKUExactCDF`, `sop_ssKU_eq` (`SOPKU.lean`), and `esr_ssKA_eq`, `esr_ssKU_eq` (`ESRSS.lean`).

---

### 2. Omitted `\zeta` factor and misaligned Taylor expansion of `F_{\hat{\gamma}_D^{(k)}}(x)`

- **Location:** `main.tex:331–334` (compiled Eq. (15)).
- **Printed statement:**
  `F_{\hat{\gamma}_D^{(k)}}(x) = 1 - \zeta + \sum_{i=1}^{\infty} \sum_{m_D=0}^{M_D-1} \frac{(-1)^i}{m_D!\, i!} (x/\lambda_D)^{i+m_D}`.
- **Correction:** Expanding `\exp(-x/\lambda_D) = \sum_{i=0}^{\infty} \frac{(-1)^i}{i!} (x/\lambda_D)^i` in Eq. (8) (`main.tex:266`) yields
  `F_{\hat{\gamma}_D^{(k)}}(x) = 1 - \zeta + \zeta \big(1 - \exp(-x/\lambda_D) \sum_{m_D=0}^{M_D-1} \frac{(x/\lambda_D)^{m_D}}{m_D!}\big) = 1 - \zeta + \zeta \exp(-x/\lambda_D) \sum_{j=M_D}^{\infty} \frac{(x/\lambda_D)^j}{j!}`.
  The printed series omits the factor `\zeta`, drops the `i = 0` terms for `m_D \ge 1`, and has the opposite sign on the series.
- **Formal counterexamples (standard Lean axioms):**
  - `Papers.arxiv_2212_11543.erratum_eq16_cdf_mismatch_zeta_half` (`M_D = 1, \zeta = 1/2, \lambda_D = 1, x = 1`).
  - `Papers.arxiv_2212_11543.erratum_eq16_cdf_mismatch_MD_two` (`M_D = 2, \zeta = 1, \lambda_D = 1, x = 1`, showing failure even when `\zeta = 1`).
- **Repaired formalization:** `erlangMixture_eq_one_sub_add_tail`, `tendsto_sop_ssKA_atTop`, `tendsto_scaled_sop_ssKA_perfect`, `tendsto_secrecyDiversityOrder_ssKA` (`SOPKA.lean`).

---

### 3. Omitted `\Gamma(M_E)` denominator factor in perfect-backhaul asymptotic OS KA SOP

- **Location:** `main.tex:401–405` (compiled Eq. (22)).
- **Printed statement:** The denominator inside the `K`-th power prints
  `\lambda_D^{M_D} (M_D!) (\prod_{i=1}^n m_E^{(i)}!) (n+1)^{\varphi^{(n)}}`, omitting `\Gamma(M_E)`.
- **Correction:** Integrating against `f_{\gamma_E^{(k)}}(y)` carries the normalization factor `1 / \Gamma(M_E)` (present in the corresponding SS formula Eq. (17) at `main.tex:356`), so the denominator must include `\Gamma(M_E)`.
- **Formal counterexample (standard Lean axioms):**
  - `Papers.arxiv_2212_11543.erratum_eq24_const_mismatch` (at `K = 1, N = 1, M_D = 1, M_E = 3, \lambda_E = 1, \rho = 2`, the printed constant evaluates to `14`, whereas the true scaled asymptotic limit `\lim_{\lambda_D \to \infty} \lambda_D P_{\mathrm{out}}` equals `7`).
- **Repaired formalization:** `osKAPerfectAsympConst`, `tendsto_scaled_sop_osKA_perfect`, `tendsto_secrecyDiversityOrder_osKA` (`SOPKA.lean`). Note that the secrecy diversity order `d = K M_D` is unaffected.

---

### 4. Omitted `\widehat{m}_D^{(k)}` in the `(1 + a)` exponent of high-SNR SS `\mathcal{I}_1^{(k)}`

- **Location:** `main.tex:554–556` (compiled Eq. (41)), also referenced in Section VI.B (`main.tex:760`).
- **Printed statement:** The denominator of the `j`-th term prints
  `(\phi^{(k,n)} - j - 1) (1 + \frac{(n+1)\lambda_D}{k\lambda_E})^{M_E + \widehat{m}_E^{(n)} - j - 1}`.
- **Correction:** Substituting `u = x + a` into `\int_1^\infty x^{\widehat{m}_D^{(k)} - 1} (x + a)^{-\phi^{(k,n)}}\,dx` yields
  `\sum_{j=0}^{\widehat{m}_D^{(k)}-1} \frac{C^{(j)}}{(\phi^{(k,n)} - j - 1)(1 + a)^{\phi^{(k,n)} - j - 1}}`,
  where `\phi^{(k,n)} = M_E + \widehat{m}_D^{(k)} + \widehat{m}_E^{(n)}`. The printed exponent omits `\widehat{m}_D^{(k)}`.
- **Formal counterexample (standard Lean axioms):**
  - `Papers.arxiv_2212_11543.erratum_eq45_integral_mismatch` (at `a = 1, \widehat{m}_D^{(k)} = 1, \phi^{(k,n)} = 2`, the exact integral `\int_1^\infty (x + 1)^{-2}\,dx` equals `1/2`, whereas the printed formula evaluates to `1`).
- **Repaired formalization:** `integral_Ioi_one_pow_div_add_pow` (`CombinatoricsAndIntegrals.lean`), `ssKAHighSNRI1`, `esr_ssKA_highSNR_eq`, `tendsto_ssKA_highSNR_sub_asymp`, `esr_ssKU_highSNR_eq` (`ESRSS.lean`).

---

### 5. Wrong exponent `\widehat{m}_E^{(k)} - \widehat{\beta}^{(k)}` in asymptotic OS equal-pole `\mathcal{I}_1^{(k)}`

- **Location:** `main.tex:723–726` (compiled Eq. (61)), also referenced in Section VI.D (`main.tex:817`).
- **Printed statement:** The power of `\frac{(n^{(q)}+1)\lambda_D}{\lambda_E}` is printed as
  `\widehat{m}_E^{(k)} - \widehat{\beta}^{(k)}`.
- **Correction:** Substituting `1 + a \approx a` into the exact equal-pole formula Eq. (58) (`main.tex:704`) combines `a^{\widehat{m}_D^{(k)} - 1 - j}` in the numerator with `a^{\widehat{\beta}^{(k)} - j - 1}` in the denominator to give
  `a^{\widehat{m}_D^{(k)} - \widehat{\beta}^{(k)}}`.
- **Formal counterexample (standard Lean axioms):**
  - `Papers.arxiv_2212_11543.erratum_eq63_asymp_limit_mismatch` (at `M_D = 2, M_E = 1, \widehat{m}_D^{(k)} = 1, \widehat{m}_E^{(k)} = 0, \widehat{\beta}^{(k)} = 2`, the scaled integral `\lambda_D \int_1^\infty (x + \lambda_D)^{-2}\,dx \to 1`, whereas the printed expression scales as `\lambda_D^{-2}` so `\lambda_D` times it converges to `0 \neq 1`, and at `a = 2` it evaluates to `1/4 \neq 1/2`).
- **Repaired formalization:** `osKAAsympI1`, `tendsto_osKA_highSNR_sub_asymp`, `tendsto_osKAAsympESR_slope`, `tendsto_osKU_highSNR_sub_asymp`, `tendsto_osKUAsympESR_slope` (`ESROS.lean`).

---

### Minor Typographical / Notational Notes (Non-Substantive)

For completeness, the following purely notational typesetting slips in `main.tex` were resolved silently in the Lean definitions:
- `main.tex:226` (Eq. (3)): LHS argument is `y` while RHS prints `x`.
- `main.tex:286, 290` (intermediate unnumbered lines between Eq. (10) and Eq. (11)): prints `x^{m_D-1}` for `x^{m_D-l}` and `\rho` for `x` (`main.tex:293` has the intended `x^{\widehat{m}_D^{(k)} - \widehat{l}^{(k)}}` and `k x / \lambda_D`).
- `main.tex:461` (prose in Section IV.C): refers to the KA OS asymptotic SOP as `1 - \zeta` rather than `(1 - \zeta)^K` (correctly stated in Section III.E, `main.tex:395`).
- `main.tex:604, 771`: braces place `\binom{\widehat{m}_D^{(k)}-1}{j}` inside the exponent of `(-1)`.
- `main.tex:649` (prose in Section V.C): writes that `\bar{\mathcal{Q}}` is empty when all `n^{(q)}` are distinct (rather than `\mathcal{Q}` being empty).
- `main.tex:661`: stray upper limit `\mathcal{Z}` on `\sum_{q \in \bar{\mathcal{Q}}}`.
- `main.tex:677, 805`: omits `\prod_{q=1}^k` in the denominator (restored in `main.tex:694, 696`).
- `main.tex:731`: prints `q \in \mathcal{Q}` instead of `q \in \bar{\mathcal{Q}}` (as in `main.tex:708`).
- `main.tex:701, 707, 717, 729`: the `t = 1` logarithmic partial-fraction terms carry a minus sign under standard partial-fraction sign conventions (`\int_1^\infty (\frac{A}{x} + \sum_v \frac{B_{v,1}}{x+a_v})\,dx = -\sum_v B_{v,1} \ln(1 + a_v)` since `A + \sum_v B_{v,1} = 0`), which is formalized with explicit partial-fraction coefficients `pfCoeffZero` / `pfCoeffProd` in `CombinatoricsAndIntegrals.lean` and `ESROS.lean`.
