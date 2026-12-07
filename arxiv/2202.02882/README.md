# Diversity Multiplexing Trade-off and Selection Gain in Media-Based Modulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ehsan Seifi and Amir K. Khandani, *Diversity Multiplexing Trade-off and
Selection Gain in Media-Based Modulation* (`arXiv:2202.02882v1`,
`DMT_arxiv.tex`), strictly inside `namespace Papers.arxiv_2202_02882`
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

All references below are to the compiled LaTeX source
`DMT_arxiv.tex` (`arXiv:2202.02882v1`,
Ehsan Seifi and Amir K. Khandani, *Diversity Multiplexing Trade-off and Selection Gain in
Media-Based Modulation*). Equation numbers refer to the compiled equation numbers in the paper,
and line numbers refer to `DMT_arxiv.tex`.

### 1. Omitted Factor of $2$ in Section 5.2, Eq. (26) (and Eq. (27))

- **Compiled location**: Section 5.2 (`Decoder Analysis`), Eq. (26) (`DMT_arxiv.tex`, lines 296–299).
- **Source statement**: Starting from the union bound over support sizes $i \in \{D, \dots, N\}$
  (Eq. (25)),
  $$P_w \le \sum_{i=D}^{N} \binom{N}{i} q^{i-D+1} \int_0^{\infty} Q\!\left(\sqrt{\frac{\mathsf{snr}\, x}{2}}\right) f(x; ni)\, \mathrm{d}x,$$
  the text invokes Eq. (10) (`DMT_arxiv.tex`, line 142) and notes that for large
  $c = \mathsf{snr}/2$, $(n+1)/((n+2)c) \le 1$, writing in Eq. (26) (`DMT_arxiv.tex`, line 299):
  $$P_w \le \sum_{i=D}^{N} \binom{N}{i} q^{i-D+1} \frac{\Gamma(\frac{ni+1}{2})}{2\sqrt{\pi}\Gamma(\frac{ni+2}{2})} (1+c)^{-\frac{ni}{2}}.$$
- **Note**: Substituting the factor $1 + \frac{ni+1}{(ni+2)c} \le 2$ from Eq. (10) yields an
  extra factor of $2$, not $1$. Dropping the bracketed term reduces the right-hand side by a
  factor of $2$, so the stated inequality in Eq. (26) (and consequently the factor-$1$ prefactor in
  Eq. (27) when $D = 1$) does not hold in general even when $(n+1)/((n+2)c) \le 1$ and
  $q < (1+c)^{n/2}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2202_02882.errata_eq299_pep_step_counterexample`
    (`Papers/arxiv_2202_02882/ExactPEP.lean`):
    1. For $n = 2$ ($N_r = 1$) and $c = 2$ ($\mathsf{snr} = 4$), we have $(n+1)/((n+2)c) = 3/8 \le 1$,
       whereas $\frac{\Gamma(3/2)}{2\sqrt{\pi}\Gamma(2)}(1+c)^{-1} = \frac{1}{12} < \frac{1 - \sqrt{2/3}}{2} = \overline{\phi(\mathbf{h}_0, \mathbf{h}_i)}$.
    2. For $n = 4$ ($N_r = 2$), $c = 2$ ($\mathsf{snr} = 4$), $i = 2$, and $q = 7 < 9 = (1+c)^{n/2}$,
       we have $(n+1)/((n+2)c) = 5/12 \le 1$, whereas $7 \cdot \frac{\Gamma(9/2)}{2\sqrt{\pi}\Gamma(5)}(1+c)^{-4} = \frac{245}{20736} < 6\,\overline{\phi_8(4)}$.
  - `Papers.arxiv_2202_02882.errata_eq299_mds_counterexample`
    (`Papers/arxiv_2202_02882/CodedDMTAchievability.lean`):
    For the $(2, 1, 2)$ MDS repetition code $\Delta$ over $\mathbb{F}_7$ (`ZMod 7`) with
    $N_r = 2$ ($n = 4$) and $\mathsf{snr} = 4$ ($c = 2$), all standing assumptions ($D = 2 \ge 2$,
    $(n+1)/((n+2)c) = 5/12 \le 1$, and $q = 7 < 9 = (1+c)^{n/2}$) hold, yet the literal sum in
    Eq. (26) is strictly smaller than `codedWordErrorBound Δ 4 4`.
- **Formalization**:
  - `codedWordErrorBound_le_geometric_sum` (`CodedDMT.lean`) retains the factor of $2$ in Eq. (27)
    for all $1 \le n$, $1 \le D$, and $c \ge 1$.
  - `codedWordErrorBound_le_geometric_sum_of_two_le_dist` (`CodedDMT.lean`) proves Eq. (27)
    literally without the factor of $2$ whenever $D \ge 2$, $1 \le n$, and $c \ge 1$, using the
    hypergeometric upper bound ${}_2F_1(1, \frac{ni+1}{2}; \frac{ni+2}{2}; \frac{1}{1+c}) \le \frac{1+c}{c}$
    and $i \ge 2 \implies 1 + c \le 2c \le ci$.
  - `codedWordErrorBound_realDim_le` (`CodedDMT.lean`) recovers the exact factor-$1$ prefactor
    $2^N / \sqrt{2\pi N_r}$ of Eqs. (3) and (31) unconditionally for all $D \ge 1$,
    $N_r \ge 1$, $c \ge 1$, and $q \le (1+c)^{r/\tau}$ with $r/\tau \le N_r$ (handling both $D = 1$
    directly via the $n = 2 N_r \ge 2$ bound and $D \ge 2$ via
    `codedWordErrorBound_le_geometric_sum_of_two_le_dist`), without affecting the asymptotic
    diversity gain $D N_r - r/\tau$.

### 2. Swapped CDF and Survival Factors in Constellation Pruning Counts (Section 6, Item (2), and Appendix A, Eq. (49))

- **Compiled location**: Section 6, Item (2) (`DMT_arxiv.tex`, line 364), and Appendix A,
  Eq. (49) (`DMT_arxiv.tex`, line 421).
- **Source statement**: For a threshold $E > 0$, constellation points with normalized energy
  $\lVert \mathbf{h} \rVert^2 / \mathsf{snr} < nE$ are removed from an $M$-point constellation
  (`DMT_arxiv.tex`, lines 356 and 401), where $\lVert \mathbf{h} \rVert^2 / \mathsf{snr} \sim \chi^2_n$
  has CDF $F(x; n)$. Item (2) states that an average of $M(1 - F(nE; n))$ points are removed, and
  Eq. (49) writes $M' = M F(nE; n)$ for the average number of remaining points.
- **Note**: Because points with energy $< nE$ are removed and points with energy $\ge nE$
  remain, the removal probability is $F(nE; n)$ and the survival probability is $1 - F(nE; n)$.
  Hence the expected number of removed points is $M F(nE; n)$ and the expected number of
  surviving points is $M(1 - F(nE; n))$; the two expressions are swapped in the text.
- **Formal counterexample**:
  `Papers.arxiv_2202_02882.errata_item2_and_eq421_counterexample`
  (`Papers/arxiv_2202_02882/SelectionGain.lean`): for $n = 2$, $M = 8$, and $E = 2 \ln 2$, we have
  $F(4 \ln 2; 2) = 1 - e^{-2 \ln 2} = 3/4$, so on average $6$ points are removed and $2$ remain,
  whereas the formulas in Item (2) and Eq. (49) give $2$ removed and $6$ remaining.
- **Formalization**: `expectedRemovedPoints M n E := M * F(nE; n)` and
  `expectedRemainingPoints M n E := M * (1 - F(nE; n))`, verified against the `mbmEnsembleMeasure`
  expectations in `expected_card_removed_eq` and `expected_card_remaining_eq` (`SelectionGain.lean`).

### 3. Omitted Minus Sign in Additional RF Mirrors Formula (Section 6 and Appendix A)

- **Compiled location**: Section 6 (`DMT_arxiv.tex`, line 368), and Appendix A, inline text
  following Eq. (49) (`DMT_arxiv.tex`, line 425).
- **Source statement**: Both inline statements write $\delta = \log_2(1 - F(nE; n))$ for the
  average number of additional RF mirrors needed to maintain the transmission rate after pruning.
- **Note**: Since $0 < 1 - F(nE; n) < 1$ for $n \ge 1$ and $E > 0$, $\log_2(1 - F(nE; n))$ is
  strictly negative, so expanding the pre-pruning constellation by $2^\delta$ would shrink rather
  than enlarge the constellation. To leave $M$ surviving points on average from an expanded
  constellation of size $M \cdot 2^\delta$, one needs $2^\delta (1 - F(nE; n)) = 1$, i.e.,
  $\delta = -\log_2(1 - F(nE; n)) > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2202_02882.errata_eq425_counterexample`
  (`Papers/arxiv_2202_02882/SelectionGain.lean`): for $n = 2$ and $E = 2 \ln 2$, we have
  `additionalRFMirrors 2 (2 * Real.log 2) = 2`, whereas the inline formula in Section 6 and
  Appendix A (`DMT_arxiv.tex`, lines 368 and 425) gives $\log_2(1 - F(4 \ln 2; 2)) = -2 < 0$.
- **Formalization**: `additionalRFMirrors n E := -Real.logb 2 (chiSquaredTailProb n (n * E))`, proved
  strictly positive for $n \ge 1$, $E > 0$ (`additionalRFMirrors_pos`) and satisfying
  `2 ^ additionalRFMirrors n E * expectedRemainingPoints M n E = M`
  (`two_rpow_additionalRFMirrors_mul_remaining` in `SelectionGain.lean`).

## Source & Attribution

- **Title**: *Diversity Multiplexing Trade-off and Selection Gain in Media-Based Modulation*
- **Author(s)**: Ehsan Seifi, Amir K. Khandani
- **Copyright**: Copyright © 2022 Ehsan Seifi, Amir K. Khandani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02882 (`arXiv:2202.02882v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modeling Notes

- **Two-sided DMT achievability for both union bounds and ensemble ML error**: In Sections 4 and 5,
  the paper derives achievable diversity-multiplexing trade-off (DMT) pairs from high-SNR
  asymptotic upper bounds on the union-bound error expressions. Matching both the union-bound
  expressions and the underlying ensemble ML error probabilities, `uncoded_mbm_achieves_dmt` proves
  two-sided `AchievesDMT` for `uncodedMBMUnionBoundError`, while `uncodedMBMEnsembleMLError_ge_highSNR`,
  `uncoded_mbm_ml_achievesDiversityGain`, and `uncoded_mbm_ml_achieves_dmt` prove matching two-sided
  bounds and exact `AchievesDMT` for the actual ensemble ML decoding error probability
  `uncodedMBMEnsembleMLError` whenever $0 \le r \le N_r$ (in addition to
  `uncodedMBMEnsembleMLError_le_highSNR`). Likewise, `codedMBM_achievesDMT_of_mds_family`,
  `exists_reedSolomon_codedMBM_achievesDMT`, and
  `exists_primeField_repetition_codedMBM_achievesDMT` prove two-sided `AchievesDMT` for
  `codedWordErrorBound`, while `codedEnsemble_mlWordError_prob_ge`,
  `codedMBM_ml_achievesDMT_of_mds_family`, `exists_reedSolomon_codedMBM_ml_achievesDMT`, and
  `exists_primeField_repetition_codedMBM_ml_achievesDMT` prove exact two-sided `AchievesDMT`
  directly for the actual ensemble ML word error probability `codedEnsembleMLWordError` across all
  eventually-valid codeword families whenever $r \ge 0$ and $r / \tau < N_r$. In particular,
  `exists_reedSolomon_codedMBM_achievesDMT` and `exists_reedSolomon_codedMBM_ml_achievesDMT` realize
  arbitrary $(N, K, N - K + 1)$ prime-field Reed–Solomon families unconditionally via Bertrand's
  postulate.
- **High-SNR selection gain asymptotics**: In Section 6 and Appendix A, the exact non-central
  chi-squared Poisson mixture (`conditional_awgn_pe_given_vector_eq_mixture`), Gauss
  hypergeometric series (`noncentralChiSquaredMixturePEP_eq_hypergeom_series`), and exact
  truncated conditional pairwise error probability `truncatedConditionalPE` (Eqs. (42)–(43))
  are connected directly to `selectionCodingGain`: `tendsto_rpow_mul_noncentralChiSquaredMixturePEP`
  establishes the exact pointwise high-SNR limit with leading constant
  $\frac{\Gamma((n+1)/2)}{2\sqrt{\pi}\Gamma((n+2)/2)}$ (which Eq. (39) approximates by
  $1/\sqrt{2\pi n}$, and which cancels identically in the selection-gain ratio),
  `tendsto_rpow_mul_truncatedConditionalPE` proves the exact truncated high-SNR limit by dominated
  convergence, and `tendsto_truncatedConditionalPE_div_zero` /
  `tendsto_truncatedConditionalPE_div_selectionCodingGain` prove that
  $P_e(E, \mathsf{snr}) / P_e(0, \mathsf{snr}) \to \gamma_c^{-n/2}$ and
  $P_e(E, \mathsf{snr}/\gamma_c) / P_e(0, \mathsf{snr}) \to 1$ as $\mathsf{snr} \to \infty$. The
  paper's explicit `≈` surrogate `highSNRConditionalPEApprox` and its closed-form truncated integral
  (`truncatedConditionalPEApprox_eq`, `selectionCodingGain_snr_scaling`) are also proved.
- **Source notation clarifications**:
  - Section 4 (`DMT_arxiv.tex`, line 157, and commented line 320) writes $N_r = 2n$, reversing
    the system-model convention $n = 2 N_r$ from Section 2 (line 87) and Figure 1
    (`system_model.pdf`, showing a $1 \times N_r$ SIMO-MBM link with $n = 2 N_r$ real dimensions).
    All formal modules consistently use `realDim Nr = 2 * Nr`, matching the exponent
    $\frac{n}{2} - r = N_r - r$ in Eq. (12) and line 157.
  - Appendix A, Eq. (39) (`DMT_arxiv.tex`, line 395) writes `=` immediately after the `≈`
    approximation in Eq. (38) (`DMT_arxiv.tex`, line 390; truncating
    ${}_2F_1(1, \frac{n+2i+1}{2}; \frac{n+2i+2}{2}; \frac{1}{1+\mathsf{snr}/4}) \approx 1$
    and approximating $\frac{\Gamma((n+1)/2)}{2\sqrt{\pi}\Gamma((n+2)/2)}$ by
    $1/\sqrt{2\pi n}$), continuing the asymptotic `≈` chain through Eq. (41).
- **Figures**: Figure 1 (`system_model.pdf`) depicts the $1 \times N_r$ SIMO-MBM system formalized
  in `Defs.lean`. Figures 2–6 (`analytical_bound.pdf`, `diversity_multiplexing_pe.pdf`,
  `diversity_multiplexing.pdf`, `selection_gain.pdf`, and `selection_gain_simulation.pdf`) plot
  numerical evaluations and Monte-Carlo simulations of the analytic bounds and are not numerical
  plot assertions in Lean.
- **Source discrepancies**: Three algebraic/sign discrepancies in `DMT_arxiv.tex` (Section 5.2
  Eq. (26), Section 6 Item (2) / Appendix A Eq. (49), and the inline RF-mirror formula in
  Section 6 and Appendix A) are documented with compiling Lean counterexamples and amended
  formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2202_02882/Defs.lean`: DMT definitions (`AchievesMultiplexingGain`,
  `AchievesDiversityGain`, `AchievesDMT`), MBM and AWGN measures, ML pairwise error probability
  (`awgn_mlPairwiseError_prob`) using canonical `ProbabilityTheory.gaussianQ`, and
  `exactPEPIntegral`.
- `Papers/arxiv_2202_02882/ExactPEP.lean`: Ensemble PEP integral via chi-squared law
  (`ensemble_pairwiseError_integral_eq`), Alouini–Goldsmith finite-sum closed form
  (`exactPEPIntegral_two_mul_eq_closedSum`), and `errata_eq299_pep_step_counterexample`.
- `Papers/arxiv_2202_02882/HypergeomPEP.lean`: Gauss hypergeometric closed form
  (`exactPEPIntegral_eq_exactPEPHypergeom`) and tight elementary upper bound
  (`exactPEPIntegral_le_pepTightUpperBound`).
- `Papers/arxiv_2202_02882/UncodedDMT.lean`: Uncoded union bound (`mbmEnsemble_mlDecodingError_prob_le`),
  high-SNR upper and lower bounds (`uncodedMBMUnionBoundError_le_highSNR`,
  `uncodedMBMUnionBoundError_ge_highSNR`, `uncodedMBMEnsembleMLError_le_highSNR`,
  `uncodedMBMEnsembleMLError_ge_highSNR`), and two-sided uncoded DMT theorems for both the union
  bound (`uncoded_mbm_achieves_dmt`) and actual ensemble ML error probability
  (`uncoded_mbm_ml_achievesDiversityGain`, `uncoded_mbm_ml_achieves_dmt`).
- `Papers/arxiv_2202_02882/CodedDMT.lean`: Support-restricted subcode cardinality bounds
  (`mds_supportRestrictedSubcode_card_le`), disjoint-subset MBM encoders (`DisjointMBMEncoder`),
  Gautschi's Gamma ratio inequality (`gamma_add_half_div_gamma_add_one_le`), and MDS coded word
  error bounds (`codedEnsemble_mlWordError_prob_le`, `codedWordErrorBound_realDim_le`,
  `blockAWGN_pairwiseError_prob`).
- `Papers/arxiv_2202_02882/CodedMLBounds.lean`: Finite-SNR lower bound on the actual MDS-coded
  ensemble ML word error probability (`codedEnsemble_mlWordError_prob_ge`).
- `Papers/arxiv_2202_02882/CodedDMTAchievability.lean`: Two-sided coded DMT theorems for MDS code
  families (`codedMBM_achievesDMT_of_mds_family`, `codedMBM_ml_achievesDMT_of_mds_family`),
  prime-field Reed–Solomon constructions (`exists_reedSolomon_codedMBM_achievesDMT`,
  `exists_reedSolomon_codedMBM_ml_achievesDMT`), prime-field repetition-code constructions
  (`exists_primeField_repetition_codedMBM_achievesDMT`,
  `exists_primeField_repetition_codedMBM_ml_achievesDMT`), and `errata_eq299_mds_counterexample`.
- `Papers/arxiv_2202_02882/SelectionGain.lean`: Energy-threshold pruning probabilities and expected
  counts (`expected_card_removed_eq`, `expected_card_remaining_eq`), additional RF mirrors
  (`additionalRFMirrors`), non-central chi-squared mixture (`conditional_awgn_pe_given_vector_eq_mixture`),
  exact truncated conditional PEP and high-SNR selection coding gain theorems
  (`truncatedConditionalPE`, `tendsto_rpow_mul_noncentralChiSquaredMixturePEP`,
  `tendsto_rpow_mul_truncatedConditionalPE`, `tendsto_truncatedConditionalPE_div_zero`,
  `tendsto_truncatedConditionalPE_div_selectionCodingGain`, `selectionCodingGain`), and
  counterexamples (`errata_item2_and_eq421_counterexample`, `errata_eq425_counterexample`).
- `## Formalization Notes`: Detailed statement discrepancies, Lean counterexamples, and
  repairs.

## Source-to-Lean Correspondence

| Paper location (`DMT_arxiv.tex`) | Mathematical content | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1.1, Eqs. (1)–(2) (lines 53–61) | Multiplexing gain $r$, diversity gain $d$, DMT pair $(r, d)$ | `AchievesMultiplexingGain`, `AchievesDiversityGain`, `AchievesDMT`, `achievesDiversityGain_of_sandwich` |
| Sec. 1.1, Eq. (3) (line 67) | Coded word error probability bound for MDS codes | `codedWordErrorBound_realDim_le` |
| Sec. 2, Eq. (4) (lines 77–105) & Fig. 1 | $1 \times N_r$ SIMO-MBM model ($n = 2N_r$, AWGN, i.i.d. Rayleigh points) | `realDim`, `halfSnr`, `awgnMeasure`, `mbmPointMeasure`, `mbmEnsembleMeasure` |
| Sec. 3, Eqs. (5)–(6) (lines 109–124) | Conditional ML PEP $Q(\lVert \mathbf{h}_0 - \mathbf{h}_i \rVert / 2)$ and ensemble PEP integral | `mlPairwiseErrorEvent`, `ProbabilityTheory.gaussianQ`, `awgn_mlPairwiseError_prob`, `exactPEPIntegral`, `hasLaw_norm_sub_sq_div_two_mul_snr`, `ensemble_pairwiseError_integral_eq` |
| Sec. 3, Eqs. (7)–(8) (lines 127–129) | Alouini–Goldsmith closed-form finite sum for even $n = 2N_r$ | `alouiniGoldsmithP`, `exactPEPClosedSum`, `exactPEPIntegral_two_mul_eq_closedSum` |
| Sec. 4, Eq. (9) (line 134) | Gauss hypergeometric ${}_2F_1$ representation of ensemble PEP | `exactPEPHypergeom`, `exactPEPIntegral_eq_exactPEPHypergeom` |
| Sec. 4, Eq. (10) (line 142) | Elementary tight upper bound on ensemble PEP | `pepTightUpperBound`, `exactPEPIntegral_le_pepTightUpperBound`, `lowerBound_le_exactPEPHypergeom` |
| Sec. 4, Eq. (11) (line 148) | Uncoded MBM ensemble union bound | `awgn_mlDecodingError_prob_le_sum_gaussianQ`, `mbmEnsemble_mlDecodingError_prob_le`, `uncodedUnionBound_le_tightUpperBound` |
| Sec. 4, Eq. (12) & lines 154–157 | Uncoded high-SNR bounds and two-sided DMT $d = N_r - r$ (union bound and ensemble ML) | `uncodedConstellationSize`, `uncodedMBMRate`, `uncodedMBMEnsembleMLError`, `uncodedMBMUnionBoundError`, `uncodedMBMUnionBoundError_le_highSNR`, `uncodedMBMUnionBoundError_ge_highSNR`, `uncodedMBMEnsembleMLError_le_highSNR`, `uncodedMBMEnsembleMLError_ge_highSNR`, `uncoded_mbm_achieves_dmt`, `uncoded_mbm_ml_achievesDiversityGain`, `uncoded_mbm_ml_achieves_dmt` |
| Sec. 5.1, Eq. (13) (line 191) | Disjoint-subset MBM codeword encoder | `DisjointMBMEncoder`, `exists_disjointMBMEncoder`, `encodeCodeword` |
| Sec. 5.2, Eq. (17) (line 249) | MDS support-restricted subcode cardinality bound $\lvert \Delta(I) \rvert \le q^{\lvert I \rvert - D + 1}$ | `supportRestrictedSubcode`, `exactSupportSubcode`, `mds_supportRestrictedSubcode_card_le`, `mds_exactSupportSubcode_card_le` |
| Sec. 5.2, Eqs. (22)–(23) (lines 284–286) | Coded pairwise distance $\chi^2_{n\lvert I \rvert}$ law, ML word error union bound, and ML lower bound | `hasLaw_codedPairwiseEnergy_div`, `codedPairwiseError_ensemble_eq_exactPEPIntegral`, `codedEnsembleMLWordError`, `codedWordErrorBound`, `codedEnsemble_mlWordError_prob_le`, `codedEnsemble_mlWordError_prob_ge` |
| Sec. 5.2, Eqs. (25)–(31) (lines 294–315) | Support-size grouping, Gautschi bound, geometric sum, and coded error bound | `codedWordErrorBound_le_sum_Icc`, `gamma_add_half_div_gamma_add_one_le`, `codedWordErrorBound_le_geometric_sum`, `codedWordErrorBound_le_geometric_sum_of_two_le_dist`, `codedWordErrorBound_le_pow_two_mul`, `codedWordErrorBound_realDim_le` |
| Sec. 5.2, Eq. (26) (lines 296–299) | Omitted factor of $2$ in Eq. (26) (formalization note) | `errata_eq299_pep_step_counterexample`, `errata_eq299_mds_counterexample` |
| Sec. 5.2, Eq. (31) & lines 313–316 | Achievable MDS-coded DMT $d = D N_r - r / \tau$ (union bound and ensemble ML) | `codedMBM_achievesDMT_of_mds_family`, `codedMBM_ml_achievesDMT_of_mds_family`, `exists_reedSolomon_codedMBM_achievesDMT`, `exists_reedSolomon_codedMBM_ml_achievesDMT`, `exists_primeField_repetition_codedMBM_achievesDMT`, `exists_primeField_repetition_codedMBM_ml_achievesDMT` |
| Sec. 6, Item (1), Eq. (32) & App. A, Eq. (48) | Selection coding gain $\gamma_c > 1$ and high-SNR SNR reduction | `selectionCodingGain`, `selectionCodingGain_gt_one`, `selectionCodingGain_rpow_half_dim`, `tendsto_truncatedConditionalPE_div_zero`, `tendsto_truncatedConditionalPE_div_selectionCodingGain` |
| Sec. 6, Item (2) (line 364) & App. A, Eq. (49) | Energy-pruned and surviving constellation counts (repaired) | `chiSquaredTailProb`, `expectedRemovedPoints`, `expectedRemainingPoints`, `expected_card_removed_eq`, `expected_card_remaining_eq`, `errata_item2_and_eq421_counterexample` |
| Sec. 6 (line 368) & App. A (line 425) | Average additional RF mirrors $\delta = -\log_2(1 - F(nE; n))$ (repaired) | `additionalRFMirrors`, `two_rpow_additionalRFMirrors_mul_remaining`, `additionalRFMirrors_pos`, `errata_eq425_counterexample` |
| App. A, Eqs. (33)–(37) (lines 377–389) | Non-central chi-squared Poisson-mixture PEP and ${}_2F_1$ expansion | `noncentralChiSquaredMixturePEP`, `conditional_awgn_pe_given_vector_eq_mixture`, `noncentralChiSquaredMixturePEP_eq_hypergeom_series` |
| App. A, Eqs. (38)–(48) (lines 390–416) | Exact high-SNR pointwise/truncated limits, asymptotic approximation, and SNR scaling | `truncatedConditionalPE`, `truncatedConditionalPE_eq_inv_tailProb_mul`, `tendsto_rpow_mul_noncentralChiSquaredMixturePEP`, `tendsto_rpow_mul_truncatedConditionalPE`, `highSNRConditionalPEApprox`, `truncatedConditionalPEApprox_eq`, `selectionCodingGain_snr_scaling` |
