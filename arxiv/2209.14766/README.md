# Outage Performance Analysis of Type-I HARQ Aided V2V Communications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of **Outage Performance Analysis of Type-I HARQ Aided V2V Communications** by Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang, Qingping Dou, and Shaodan Ma (`arXiv:2209.14766v1`).

## Source & Attribution

- **Title**: *Outage Performance Analysis of Type-I HARQ Aided V2V Communications*
- **Author(s)**: Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang, Qingping Dou, Shaodan Ma
- **Copyright**: Copyright © 2022 Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang, Qingping Dou, Shaodan Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14766 (`arXiv:2209.14766v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, identities, and theorems in Sections I–VII of `arXiv:2209.14766v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems (Monte-Carlo simulation curves and empirical plots in Section VI are outside the scope of theorem proving; all analytical claims and benchmark parameter configurations from Section VI are proved):

1. **MIMO keyhole channel model and Type-I HARQ mutual information (Section II)**:
   - The $N_R \times N_T$ rank-one MIMO keyhole channel matrix $\mathbf{H} = \mathbf{u} \mathbf{v}^{\mathrm{H}}$ (`keyholeChannelMatrix`), its rank bound $\mathrm{rank}(\mathbf{H}) \le 1$ (`rank_keyholeChannelMatrix_le_one`) and exact rank-one property for nonzero channel vectors (`rank_keyholeChannelMatrix_eq_one`), Gram matrix identity $\mathbf{H}\mathbf{H}^{\mathrm{H}} = \lVert \mathbf{v} \rVert^2 \mathbf{u}\mathbf{u}^{\mathrm{H}}$ (`keyholeChannelMatrix_mul_conjTranspose`), and Sylvester/Weinstein–Aronszajn determinant reduction $\det(\mathbf{I}_{N_R} + \frac{\gamma_k}{N_T} \mathbf{H}_k \mathbf{H}_k^{\mathrm{H}}) = 1 + \frac{\gamma_k}{N_T} \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$ (`det_one_add_smul_keyholeChannelMatrix_mul_conjTranspose`).
   - Single-round mutual information (`roundMutualInfo`) and $K$-round Type-I HARQ accumulated mutual information $I = \max_{k=1,\dots,K} \log_2 \det[\mathbf{I}_{N_R} + \frac{\gamma_k}{N_T} \mathbf{H}_k \mathbf{H}_k^{\mathrm{H}}]$ (`accumulatedMutualInfo`), together with the Euclidean-norm equivalence for the keyhole channel gain $X_k = \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$ (`keyholeGain`, `keyholeGain_eq_euclidean_norm_sq`).

2. **Exact equivalent channel gain law and canonical Meijer $G$-function outage probability (Section III)**:
   - Isotropic proper complex Gaussian probability measures $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_R}) \otimes \mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_T})$ for single-round (`keyholeRoundMeasure`) and $K$ independent Type-I HARQ rounds (`keyholeHARQMeasure`), central chi-square bridge $2\lVert \mathbf{w} \rVert^2 \sim \chi^2_{2n}$ (`map_two_mul_sum_norm_sq_eq_chiSquared`), and independent $\mathrm{Gamma}(N_R, 1)$ and $\mathrm{Gamma}(N_T, 1)$ squared-norm laws (`map_keyholeGain_keyholeRoundMeasure`).
   - Exact Bessel-$K$ probability density function $f_{X_k}(x) = \frac{2 x^{(N_T + N_R)/2 - 1} K_{|N_T - N_R|}(2\sqrt{x})}{\Gamma(N_T)\Gamma(N_R)}$ (`keyholeGainPDF`) and proof that it is the Lebesgue density of $X_k = \lVert \mathbf{u}_k \rVert^2 \lVert \mathbf{v}_k \rVert^2$ (`map_keyholeGain_eq_withDensity`, `hasPDF_keyholeGain`).
   - Direct use of the canonical Mellin–Barnes Meijer $G$-function `Real.meijerG` (via `PaperLib.Analysis.SpecialFunctions.MeijerG.BesselK`) for $G_{0,2}^{2,0}(-; N_T, N_R \mid x)$ and $G_{1,3}^{2,1}(1; N_T, N_R, 0 \mid x)$, yielding the exact PDF, CDF, and $K$-round Type-I HARQ outage probability formulas (`keyholeGainPDF_eq_meijerG`, `keyholeGainCDF_eq_meijerG`, `hasLaw_outageProb_eq_prod_cdf`, `outageProb_eq_prod_round_and_cdf`, `hasLaw_outageProb_eq_prod_meijerG`, `outageProb_eq_prod_meijerG`).

3. **High-SNR asymptotic outage probability (Section IV)**:
   - Small-argument asymptotics of the modified Bessel function $K_\tau(x)$ as $x \to 0^+$ for $\tau > 0$ (`tendsto_besselK_div_small_arg_pos`) and $\tau = 0$ (`neg_log_sub_one_half_le_besselK_zero`, `tendsto_besselK_zero_div_neg_log`).
   - Asymptotic outage integral (`asympOutageIntegral`), closed-form asymptotic outage probability $P_{\mathrm{out}}^{\mathrm{Type-I}}$ (`asympOutageProb`), and Theorem 1 proving $\lim_{\gamma_k \to \infty} P_{\mathrm{out}} / P_{\mathrm{out}}^{\mathrm{Type-I}} = 1$ in both the equal-antenna ($N_T = N_R$) and unequal-antenna ($N_T \ne N_R$) regimes (`tendsto_outageProb_div_asympOutageProb`, `tendsto_outageProb_const_div_asympOutageProb`).

4. **Diversity order, modulation and coding gain, rate convexity, and Section VI verification (Sections V–VI)**:
   - Strict monotonicity (`strictMonoOn_asympOutageProb_rate`, `strictMonoOn_asympOutageProb_rate_of_ne`) and convexity (`convexOn_asympOutageProb_rate`, `convexOn_asympOutageProb_rate_of_ne`) of the asymptotic outage probability with respect to the transmission rate $R$ on $[0, \infty)$, monotonicity of the exact outage probability (`monotone_outageProb_rate`), and strict outage improvement of Type-I HARQ over No-HARQ (`outageProb_strictAnti_rounds`, `outageProb_lt_noHARQ`).
   - Diversity order $d = K \min(N_T, N_R)$ (`diversityOrder`), the log-log high-SNR slope limits $-\lim_{\gamma \to \infty} \frac{\log P_{\mathrm{out}}(\gamma)}{\log \gamma} = K \min(N_T, N_R)$ (`tendsto_neg_log_outageProb_div_log_snr`, `tendsto_neg_log_asympOutageProb_div_log_snr`, and base-independent `tendsto_neg_logb_outageProb_div_logb_snr`), strict spatial diversity loss $K \min(N_T, N_R) < K N_T N_R$ whenever $1 < N_T$ or $1 < N_R$ (`diversityOrder_lt_full_mimo`), modulation and coding gain $\mathcal{C}(R)$ (`codingGain`, `generalCodingGain`, `asympOutageProb_const_eq_codingGain`, `asympOutageProb_const_eq_generalCodingGain`, `isLittleO_outageProb_sub_generalCodingGain`, `strictAntiOn_codingGain_rate`, `strictAntiOn_generalCodingGain_rate`), and joint verification on all three Section VI antenna configurations $(N_T, N_R, K, R) \in \{(2,2,3,3), (3,2,3,3), (2,3,3,3)\}$ (`benchmark_equal_antennas`, `benchmark_unequal_antennas`, `benchmark_unequal_antennas_rx`).

## Section-to-Module Mapping

| Paper section | Equations & results | Lean module |
|:--- |:--- |:--- |
| Section II: System Model | Keyhole channel model and Type-I HARQ mutual information, Eqs. (1)–(2) | `Papers/arxiv_2209_14766/ExactOutage.lean` |
| Section III: Analysis of Exact Outage Probability | Exact channel gain PDF/CDF and Meijer $G$-function outage probability, Eqs. (3)–(7) | `Papers/arxiv_2209_14766/ExactOutage.lean` |
| Section IV: Analysis of Asymptotic Outage Probability | High-SNR Bessel-$K$ asymptotics and Theorem 1, Eqs. (8)–(12) | `Papers/arxiv_2209_14766/AsymptoticOutage.lean` |
| Section V: Discussions of Asymptotic Results | Diversity order and modulation and coding gain, Eqs. (13)–(15) | `Papers/arxiv_2209_14766/PerformanceMetrics.lean` |
| Section VI: Numerical Analysis | Rate monotonicity, rate convexity, Type-I HARQ vs. No-HARQ, and benchmark parameters | `Papers/arxiv_2209_14766/PerformanceMetrics.lean` |
