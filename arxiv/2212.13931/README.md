# Formalization of arXiv:2212.13931v3

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Transmitter Selection for Secrecy Against Colluding Eavesdroppers with Backhaul Uncertainty  
**Authors:** Burhan Wafai, Ankit Dubey, Chinmoy Kundu  
**Source:** [arXiv:2212.13931v3](https://arxiv.org/abs/2212.13931) (`BACKHAUL_BW.tex`)

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical results
in Sections II–VII of `arXiv:2212.13931v3` under standard Lean axioms. The paper analyzes physical
layer secrecy over a multi-transmitter network with $N$ transmitters, a single destination user,
$K$ colluding eavesdroppers (maximal-ratio combining, i.n.i.d. Rayleigh fading), and independent
Bernoulli backhaul reliability $s \in (0, 1]$, comparing three transmitter selection schemes
(`MIN-ES`, `TTS`, `OTS`) under two backhaul knowledge models (`BKU` and `BKA`).

## Source & Attribution

- **Title:** Transmitter Selection for Secrecy Against Colluding Eavesdroppers with Backhaul Uncertainty
- **Authors:** Burhan Wafai, Ankit Dubey, and Chinmoy Kundu
- **Original copyright:** Copyright (c) 2023 Burhan Wafai, Ankit Dubey, and Chinmoy Kundu
- **Source URL & version:** https://arxiv.org/abs/2212.13931 (`arXiv:2212.13931v3`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of warranties (CC BY 4.0 §5):** The adapted material is provided as-is, without warranties or representations of any kind.
- **Modifications & non-endorsement:** Adapted into an AI-generated Lean 4 formalization translating and proving the mathematical definitions, lemmas, closed-form distributions, ergodic secrecy rates, and asymptotic laws; no endorsement by the original authors is implied.

## Formalization Notes

During formalization of `arXiv:2212.13931v3` (`BACKHAUL_BW.tex`), several minor typographical omissions and sign/argument discrepancies in intermediate or closed-form display equations were identified, documented with explicit counterexamples, and sharply repaired:

1. **Missing index factor in `TTS-BKU` SNR-ratio CDF (`BACKHAUL_BW.tex:503`, Eq. `gamma_r_tts_without`):**  
   In `BACKHAUL_BW.tex:501-502`, the integrand contains $e^{-n\lambda_{\mathrm{D}}(y(x+1)-1)}$, whose integral yields $e^{-n\lambda_{\mathrm{D}}(y-1)} / (ny\lambda_{\mathrm{D}} + \lambda_{\mathrm{E}}^{(k)})$ (matching Section IV-C, `BACKHAUL_BW.tex:736`). However, the displayed closed form at `BACKHAUL_BW.tex:503` omits the factor $n$ in the exponent and writes $e^{-\lambda_{\mathrm{D}}(y-1)}$.  
   - **Disproof of literal printed form:** `Papers.arxiv_2212_13931.counterexample_gamma_r_tts_without_literal` (`TtsBku.lean`, $N=2, K=1, s=1, \lambda_{\mathrm{D}}=1, \lambda_{\mathrm{E}}=(1), y=2$).  
   - **Sharp repair:** `Papers.arxiv_2212_13931.cdf_snrRatioTtsBku_eq` (`TtsBku.lean`), together with `sop_ttsBku_eq` and `nzsr_ttsBku_eq`.

2. **Missing index factor and superscript in `TTS-BKA` SNR-ratio CDF (`BACKHAUL_BW.tex:546`, Eq. `gamma_r_tts_with`):**  
   In `BACKHAUL_BW.tex:544`, the integrand contains $e^{-q\lambda_{\mathrm{D}}(y(x+1)-1)}$, whereas line `546` omits $q$ in $e^{-\lambda_{\mathrm{D}}(y-1)}$ and prints $\lambda_E$ without the superscript $(k)$ (matching Section IV-D, `BACKHAUL_BW.tex:749-750`, which restores $q\lambda_{\mathrm{D}}$ and $\lambda_{\mathrm{E}}^{(k)}$).  
   - **Disproof of literal printed form:** `Papers.arxiv_2212_13931.counterexample_gamma_r_tts_with_literal` (`TtsBka.lean`, $N=2, K=1, s=1, \lambda_{\mathrm{D}}=1, \lambda_{\mathrm{E}}=(1), y=2$).  
   - **Sharp repair:** `Papers.arxiv_2212_13931.cdf_snrRatioTtsBka_eq` (`TtsBka.lean`), together with `sop_ttsBka_eq` and `nzsr_ttsBka_eq`.

3. **OTS ESR incomplete-gamma lower limit, exponent sign, and summation sign (`BACKHAUL_BW.tex:765-768, 775-777`, Eq. `ERG_OTS_with`):**  
   The displayed OTS ESR closed forms in Section IV-E/F write $\Gamma[l_k - i_k, -(\lambda_{\mathrm{D}} + \lambda_{\mathrm{E}}^{(k)})\tilde{i}_k]$ with a negative second argument and nonpositive first argument $l_k - i_k \le 0$. Under the paper's own integral definition $\Gamma[m, x] = \int_x^\infty t^{m-1} e^{-t}\,dt$ (`BACKHAUL_BW.tex:768`), the integrand $t^{m-1} e^{-t}$ is non-integrable across $t = 0$ for any negative lower limit $x < 0$ and $m \le 0$. Evaluating $\int_1^\infty e^{-a(x-1)}/(x+c)^j\,dx$ via substitution $t = a(x+c)$ produces the positive lower limit $+a(1+c) = +(\lambda_{\mathrm{D}} + \lambda_{\mathrm{E}}^{(k)})\tilde{i}_k$ and positive power $a^{j-1}$.  
   - **Non-integrability proof:** `Papers.arxiv_2212_13931.not_integrableOn_upperIncompleteGamma_neg_lower` (`ErgodicSecrecyRate.lean`).  
   - **Sharp repair:** `Papers.arxiv_2212_13931.esr_otsBku_eq` and `Papers.arxiv_2212_13931.esr_otsBka_eq` (`ErgodicSecrecyRate.lean`), evaluated via `expPoleTail`, `otsZeroRes`, and `otsPoleRes`.  
   - *(Note on `BACKHAUL_BW.tex:440`, `730-731`, `746-747`, `961`: minor typographical discrepancies in intermediate integrands or typesetting of $\lambda_{\mathrm{E}}^{(k)}$ placement are likewise resolved cleanly in the corresponding exact theorems; e.g. `ErgodicSecrecyRate.lean` and `AsymptoticEsr.lean`.)*

4. **First-order high-SNR SOP coefficients in Section VI (`BACKHAUL_BW.tex:860, 875, 891`, Eqs. `sop_mines_high_snr`, `sop_tts_high_snr`, `sop_ots_high_snr`):**  
   For $\rho = 2^{R_{th}} > 1$, the first-order SOP approximations omit: (i) $\rho$ in $\rho / \tilde{\lambda}_{\mathrm{E}}(\mathbf{i})$ at `BACKHAUL_BW.tex:860`, (ii) the binomial coefficient $\binom{N}{n}$ at `BACKHAUL_BW.tex:875`, and (iii) $\rho$ and $1/\lambda_{\mathrm{E}}^{(k)}$ at `BACKHAUL_BW.tex:891`. The diversity orders ($d = 1$ for `MIN-ES`, $d = N$ for `TTS` and `OTS`) remain true.  
   - **Disproofs of literal printed coefficients:** `counterexample_sop_mines_high_snr_literal`, `counterexample_sop_tts_high_snr_literal`, and `counterexample_sop_ots_high_snr_literal` (`AsymptoticSopDiversity.lean`).  
   - **Sharp repairs & diversity orders:** `tendsto_sop_minEs_perfect_div_lamD`, `diversityOrder_minEs_eq_one`, `tendsto_sop_tts_perfect_div_lamD_pow`, `diversityOrder_tts_eq_N`, `tendsto_sop_ots_perfect_div_lamD_pow`, and `diversityOrder_ots_eq_N` (`AsymptoticSopDiversity.lean`).

5. **General-$K$ high-SNR OTS ESR expressions in Section VII-C (`BACKHAUL_BW.tex:1035-1053`, Eqs. `ERG_OTS_without_high`, `erg_asym_ots_with`):**  
   For $K = 1, n = 1$, $\int_1^\infty \frac{dx}{x(x+a)} = \frac{1}{a}\ln(1 + a)$ (and for general $K \ge 1, n \ge 1$, the partial-fraction expansion of $\frac{1}{x \prod_{k=1}^K (x + a_k)^{i_k}}$ with $a_k = \lambda_{\mathrm{E}}^{(k)} / \lambda_{\mathrm{D}}$ yields $-\mathrm{Res}_{x=-a_k} \ln(1 + a_k)$ plus rational terms for higher-order poles $j \ge 2$). In `BACKHAUL_BW.tex:1042-1045`, the displayed closed form writes $\ln(\lambda_{\mathrm{E}}^{(k)} / \lambda_{\mathrm{D}})$ instead of the partial-fraction residues and $\ln(1 + \lambda_{\mathrm{E}}^{(k)} / \lambda_{\mathrm{D}})$ (and at $a_1 = 1$, $\ln 1 = 0$ whereas the true high-SNR OTS-BKU ESR is $1$), while `BACKHAUL_BW.tex:1050-1052` additionally omits the product of PDF weights and has a duplicated outer $\sum_{k=1}^K$.  
   - **Disproofs of literal printed forms:** `Papers.arxiv_2212_13931.counterexample_erg_ots_without_high_literal` and `Papers.arxiv_2212_13931.counterexample_erg_asym_ots_with_literal` (`AsymptoticOtsEsr.lean`).  
   - **Sharp repairs:** `Papers.arxiv_2212_13931.esr_highSnrOtsBku_eq` and `Papers.arxiv_2212_13931.esr_highSnrOtsBka_eq` (`AsymptoticOtsEsr.lean`).

## Module Map & Coverage

| Paper Section / Result | Module | Key Declarations |
|---|---|---|
| Umbrella export | `Papers.arxiv_2212_13931` | Re-exports all 16 modules below |
| §II Definitions & Schemes | `Defs.lean` | `bernoulliBool`, `colludingEavesSNR`, `snrRatio`, `gatedSnrRatio`, `secrecyRate`, `nzsr`, `sop`, `esr`, `snrRatio{MinEs,Tts,Ots}{Bku,Bka}` |
| §II Canonical Probability Space | `CanonicalSpace.lean` | `CanonicalBackhaulOmega`, `canonicalBackhaulMeasure`, `hasLaw_*`, `iIndepFun_*`, `indepFun_*` |
| §II Channel Laws & Metrics (Eqs. 1–11) | `SystemModel.lean` | `cdf_colludingEavesSNR_eq`, `pdf_colludingEavesSNR_eq`, `sop_eq_cdf_exp2`, `nzsr_eq_one_sub_sop_zero`, `esr_eq_integral_cdf`, `cdf_gatedSnrRatio_eq` |
| Helper Integrals & Limits | `IntegralIdentities.lean`, `ChannelHelpers.lean`, `AsymptoticLimits.lean` | `integral_Ioi_one_exp_neg_div_mul_add`, `integral_Ioi_one_exp_neg_div_add_pow`, `ots_partial_fraction`, `tendsto_exp_mul_expIntegralE1_add_log`, `tendsto_neg_log_div_log_inv` |
| §III-A `MIN-ES-BKU` (Lemma 1, Eqs. 10–14) | `MinEsBku.lean`, `NonVacuity.lean` | `cdf_minEavesSnrBku_eq`, `hasDerivAt_cdf_minEavesSnrBku`, `map_minEavesSnrBku_eq_withDensity`, `cdf_snrRatioMinEsBku_eq`, `sop_minEsBku_eq`, `nzsr_minEsBku_eq` |
| §III-B `MIN-ES-BKA` (Lemma 2, Eqs. 15–20) | `MinEsBka.lean`, `NonVacuity.lean` | `cdf_minEavesSnrBka_eq`, `map_minEavesSnrBka_eq_dirac_add_withDensity`, `hasDerivAt_cdf_minEavesSnrBka`, `cdf_snrRatioMinEsBka_eq`, `sop_minEsBka_eq`, `nzsr_minEsBka_eq` |
| §III-C `TTS-BKU` (Lemma 3, Eqs. 21–24) | `TtsBku.lean` | `cdf_maxDestSnrBku_eq`, `cdf_snrRatioTtsBku_eq`, `sop_ttsBku_eq`, `nzsr_ttsBku_eq`, `counterexample_gamma_r_tts_without_literal` |
| §III-D `TTS-BKA` (Lemma 4, Eqs. 25–28) | `TtsBka.lean` | `cdf_maxDestSnrBka_eq`, `cdf_snrRatioTtsBka_eq`, `sop_ttsBka_eq`, `nzsr_ttsBka_eq`, `counterexample_gamma_r_tts_with_literal` |
| §III-E/F `OTS-BKU` & `OTS-BKA` | `OtsCdf.lean` | `cdf_maxSnrRatio_eq`, `cdf_snrRatioOtsBku_eq`, `cdf_snrRatioOtsBka_eq`, `sop_ots{Bku,Bka}_eq`, `nzsr_ots{Bku,Bka}_eq` |
| §IV Exact ESR (all 6 schemes) | `ErgodicSecrecyRate.lean` | `esr_{minEs,tts,ots}{Bku,Bka}_eq`, `not_integrableOn_upperIncompleteGamma_neg_lower`, `esr_canonical_joint_witness` |
| §V–VI Asymptotic SOP & Diversity Order | `AsymptoticSopDiversity.lean` | `tendsto_sop_*`, `tendsto_nzsr_*`, `diversityOrder_minEs_eq_one`, `diversityOrder_{tts,ots}_eq_N`, `counterexample_sop_*` |
| §VII Asymptotic ESR & $K=1$ ($N=1$) | `AsymptoticEsr.lean` | `tendsto_esr_{minEs,tts}{Bku,Bka}_asymp`, `cdf_highSnrOts{Bku,Bka}_eq`, `tendsto_esr_highSnrOts{Bku,Bka}_k1_asymp`, `slope*`, `offset*` |
| §VII-C General-$K$ OTS ESR & General-$N$ Offset Comparisons | `AsymptoticOtsEsr.lean` | `esr_highSnrOts{Bku,Bka}_eq`, `counterexample_erg_{ots_without_high,asym_ots_with}_literal`, `offsetOts{Bku,Bka}K1_lt_offset{MinEs,Tts}{Bku,Bka}` (for arbitrary $N \ge 1$) |
| Non-Vacuity Witnesses | `NonVacuity.lean`, `AsymptoticEsr.lean`, `AsymptoticOtsEsr.lean` | `nonvacuity_channel_model`, `nonvacuity_sop_witness`, `nonvacuity_sop_minEsBku_pos`, `nonvacuity_asymp_esr_witness`, `nonvacuity_asymp_ots_k1_witness`, `nonvacuity_asymp_ots_general_witness` |
