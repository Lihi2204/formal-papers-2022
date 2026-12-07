# Formalization of `arXiv:2202.02110v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints** (`arXiv:2202.02110v2`, `main.tex`).

All declarations live strictly inside `namespace Papers.arxiv_2202_02110` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Formalization notes for `main.tex` (`arXiv:2202.02110v2`: Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints*).

Every item below cites compiled lines of `main.tex` (`arXiv:2202.02110v2`) and is resolved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2202_02110`.

---

### 1. User-2 single-user bound (8) (`k = 2`) under full-block sum power constraint when $p < 1$

- **Source location**: Theorem 1, Eq. (8) (`main.tex:183`), Corollary 1 (`main.tex:202–207`), and Eq. (3) (`main.tex:145`, `arXiv:2202.02110v2`).
- **Note**: Theorem 1 (and by cross-reference Corollary 1) states Eq. (8) for both $k = 1, 2$ under the full-block sum power constraint $\mathcal{F}_{\mathrm{max}}^{n_1}(\mathsf{P}) = \{x^{n_1} : \|x^{n_1}\|^2 \le n_1 \mathsf{P}\}$ (`spcSet n₁ P`). When $n_2 < n_1$ ($p = n_2 / n_1 < 1$), a full-block code in $\mathcal{F}_{\mathrm{max}}^{n_1}(\mathsf{P})$ can place up to $n_1 \mathsf{P} = n_2 (\mathsf{P} / p)$ energy in the first $n_2$ symbols and zero energy in the remaining $n_1 - n_2$ symbols, achieving an effective per-symbol SNR of $h_2 \mathsf{P} / p > h_2 \mathsf{P}$ for user 2. Consequently, Eq. (8) at power $\mathsf{P}$ does not hold as stated for arbitrary codes in `spcSet n₁ P`.
- **Lean counterexample**: `exists_spcSet_exceeding_m2_singleUser_bound` (`Papers/arxiv_2202_02110/SatoOuterBound.lean`) constructs, for every $0 < h_2$, $0 < \mathsf{P}$, $\varepsilon \in (0, 1/2)$, and arbitrary additive constant $C_0 \in \mathbb{R}$, an achievable $(n_1, 1)$ code in `spcSet n₁ P` concentrating energy in coordinate `0` whose user-2 message size $M_2$ strictly exceeds
  $$\mathsf{C}(h_2 \mathsf{P}) - \sqrt{\mathsf{V}(h_2 \mathsf{P})}\,Q^{-1}(\varepsilon) + C_0.$$
- **Formalization resolution**: In `heterogeneous_sato_outer_bound` (`Papers/arxiv_2202_02110/SatoOuterBound.lean`), user 2 satisfies Eq. (8) unconditionally on `spcSet n₁ P` at effective prefix power $\mathsf{P} / p$ (matching $\mathsf{P}$ when $p = 1$), and satisfies Eq. (8) at power $\mathsf{P}$ whenever codewords also obey the $n_2$-prefix power constraint `prefixSpcSet n₁ n₂ hn P P` ($\|x^{n_2}\|^2 \le n_2 \mathsf{P}$). Corollary 1 (`homogeneous_sato_outer_bound`, paired with `hb_user1_rate_converse` and `hb_user2_rate_converse`) inherits this same `k = 2` single-user bound repair whenever $n_2 < n_1$.

---

### 2. Suffix energy bound (43) and $Q^{-1}(\epsilon)$ vs. $Q^{-1}(2\epsilon)$ in Appendix B

- **Source location**: Appendix B, Eqs. (43)–(46) (`main.tex:430–442`, `arXiv:2202.02110v2`).
- **Discrepancies**:
  1. `main.tex:430–433` bounds $0 \le \sum_{i=n_2+1}^{n_1} x_i^2 \le (n_1 - n_2) \mathsf{P}$ in the denominator of $r_{m,\rho}(n_1)$ when $\mathsf{V}_{\rho,2} < 0$ (which occurs whenever $\mathsf{P}^2 < 1 / (h_1 h_\rho)$). Under `spcSet n₁ P` alone, the suffix energy $S_2 := \sum_{i=n_2+1}^{n_1} x_i^2$ can be as large as $n_1 \mathsf{P}$ rather than $(1 - p) n_1 \mathsf{P}$, making $\mathsf{V}_{\rho_1, 1} + \mathsf{V}_{\rho_1, 2} (S_2 / n_1)$ smaller than $\mathsf{V}_{\mathrm{s}}^*$ (even potentially non-positive if $(1-p)n_1 \mathsf{P}$ is replaced by $n_1 \mathsf{P}$ directly without compensating for the mean).
  2. `main.tex:436` writes $2\epsilon \ge Q(\cdot) - \bar{\mathsf{B}} / \sqrt{n_1}$, after which `main.tex:441–442` writes $Q^{-1}(\epsilon + \bar{\mathsf{B}} / \sqrt{n_1})$ and $Q^{-1}(\epsilon)$, whereas Theorem 1, Eq. (9) (`main.tex:184`) states the intended $Q^{-1}(2\epsilon)$.
- **Formalization resolution**: In `coop_codeword_outage_gt_of_rate_exceeded` and `cooperative_sato_sum_rate_bound` (`Papers/arxiv_2202_02110/SatoOuterBound.lean`), the sum-rate converse Eq. (9) with $Q^{-1}(2\varepsilon)$ is proved **unconditionally** on `spcSet n₁ P` for all $0 < h_1 \le h_2$, $p \in (0, 1]$, $0 < \mathsf{P}$, and $\varepsilon \in (0, 1/4)$ by keeping the strictly negative linear mean shift $\mathsf{C}_{\rho_1, 2} S_2$ (`cRho2 < 0` for $h_1 < h_2$) and absorbing the difference $\sqrt{V_{\mathrm{s}}} - \sqrt{V_x}$ via difference of squares for sufficiently large $n_1$.

---

### 3. Asymptotic prefactor evaluation in Lemma 2

- **Source location**: Lemma 2 and Appendix C.2 (`main.tex:527–532, 720, 748–755`, `arXiv:2202.02110v2`).
- **Note**: In Appendix C.2 (`main.tex:720–755`), the Radon–Nikodym upper envelope,
  $$\Phi(n_1, \mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p) := \mathsf{K}_1(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}) \exp\!\left(-\frac{n_1}{2} f(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p)\right),$$
  is minimized in the exponent $f$ at $t_{\mathrm{I}} = t_{\mathrm{II}} = 1 + \mathsf{P}$ (where $f = 0$ and $\nabla f = 0$), and the paper then evaluates the non-constant prefactor $\mathsf{K}_1$ at $t_{\mathrm{I}} = t_{\mathrm{II}} = 1 + \mathsf{P}$ to obtain $c^2 (1 + \mathsf{P})^2 / (1 + 2\mathsf{P})$. However, for **every** fixed blocklength $n_1 \ge 1$, $\mathsf{P} > 0$, and $p \in \mathbb{R}$, $\partial_1 f(\mathsf{P}, 1+\mathsf{P}, 1+\mathsf{P}, p) = 0$ while $\partial_1 \mathsf{K}_1(\mathsf{P}, 1+\mathsf{P}, 1+\mathsf{P}) > 0$, so small perturbations $t_{\mathrm{I}} > 1 + \mathsf{P}$ strictly violate the bound $\Phi \le c^2 (1 + \mathsf{P})^2 / (1 + 2\mathsf{P})$.
- **Lean counterexample**: `compositeRnApprox_gt_rnConstComposite` (`Papers/arxiv_2202_02110/CompositeShell.lean`) proves that for every $n_1 : \mathbb{N}$, $\mathsf{P} > 0$, and $p : \mathbb{R}$, there exists $t_{\mathrm{I}} > 0$ such that
  $$\frac{729 \pi}{8} \frac{(1 + \mathsf{P})^2}{1 + 2\mathsf{P}} < \mathrm{compositeRnApprox}\, n_1\, \mathsf{P}\, t_{\mathrm{I}}\, (1 + \mathsf{P})\, p.$$
- **Formalization resolution**: Lemma 2 (`composite_shell_rn_bound` in `Papers/arxiv_2202_02110/CompositeShell.lean`) is proved unconditionally for **all** $1 \le n_2 \le n_1$, $g > 0$, and $\mathsf{P} \ge 0$ with the paper's exact constant $(729 \pi / 8) (1 + g\mathsf{P})^2 / (1 + 2g\mathsf{P})$ by establishing a sharpened uniform non-asymptotic single-shell envelope `shellOutputDensity_le_pOutShellWithConst` with constant $12$ (`ShellSmallDimBound.lean`, `ShellOutputBound.lean`), proving `pOutShellWithConst_le_rn_mul_blockAwgnRefDensity` globally via single-variable monotonicity and tail bounds (`12 * exp(1/4) < 27 * √(π / 8)`), and multiplying the two sub-block bounds. The exact nonnegativity of `rnExponentF` (`rnExponentF_nonneg`) is also formalized independently.

---

### 4. Appendix C.1 SIC Phase 1 typographical slips and $O(1/\sqrt{n_2})$ quadratic residual

- **Source location**: Appendix C.1 (`main.tex:559, 596, 601–602, 606–609, 619`, `arXiv:2202.02110v2`).
- **Discrepancies**:
  1. `main.tex:559` writes that user 2 "subtracts $x_1^{n_2}(\hat{m}_1)$ from $y_2^{n_2}$ to obtain $\tilde{y}_2^{n_2} = \sqrt{h_2} x_2^{n_2} + z_2^{n_2}$," omitting the gain factor $\sqrt{h_2}$ from Eq. (1) (`p2pChannelKernel_awgn_map_sub` subtracts $\sqrt{h_2}\,x_1^{n_2}$).
  2. `main.tex:596` writes $n \mathsf{C}(g_2 \mathsf{P}_1)$ instead of $n_2 \mathsf{C}(g_2 \mathsf{P}_1)$; `main.tex:601–602` writes $\mathsf{V}(\mathsf{P}_1)$ and $\mathsf{B}(\mathsf{P}_1)$ (and `main.tex:619` writes $\mathsf{V}(\mathsf{P}_1)$ inside the inner square root) instead of $\mathsf{V}(g_2 \mathsf{P}_1)$ and $\mathsf{B}(g_2 \mathsf{P}_1)$.
  3. `main.tex:606–609` drops an $O(1/\sqrt{n_2})$ residual $(\log_2 \tilde{\mathsf{K}} + L_2 \mathsf{B}(g_2 \mathsf{P}_1)/\sqrt{n_2}) / \sqrt{n_2 \mathsf{V}(g_2 \mathsf{P}_1)}$ before solving Eq. (80) to obtain Eq. (18).
- **Formalization resolution**: `Sic1Channel.lean` uses the corrected effective gain $g_2 \mathsf{P}_1$ and blocklength $n_2$ throughout. In `EarlyDecoding.lean` (`earlyDecoding_composite_shell` and `earlyDecoding_composite_shell_ratio`), Eq. (18) (`main.tex:243`) is used **verbatim** with zero slack in $n_2$ by allocating $\varepsilon_{\mathrm{SIC},1}$ cleanly to the Gaussian outage tail in SIC Phase 1 and absorbing the `O(1 / √n₂)` confusion, Radon–Nikodym, and Chebyshev residuals into User 2's `O(1)` rate backoff `- C₀` via the Lipschitz property of `gaussianQInv` on $[\varepsilon_{\mathrm{SIC},2}/2, \varepsilon_{\mathrm{SIC},2}]$.

---

### 5. Appendix C.1 User-1 noise variance notation and power typo

- **Source location**: Appendix C.1 (`main.tex:630, 647`, `arXiv:2202.02110v2`).
- **Discrepancies**:
  1. `main.tex:630` writes $\tilde{Z}_{1,i} \sim \mathcal{N}(0, \sigma_i)$ where `main.tex:631–634` defines $\sigma_i = 1 + h_1 \bar{\mathsf{P}}_2$ ($i \le n_2$) and $\sigma_i = 1$ ($i > n_2$), which is the **variance** (matching `main.tex:638` and Eq. (87)) rather than the standard deviation.
  2. `main.tex:647` writes $\bar{\mathsf{C}}_1 := p \mathsf{C}(g_1 \bar{\mathsf{P}}_1) + (1 - p) \mathsf{C}(h_1 \bar{\mathsf{P}}_1)$ as a typo for $\mathsf{P}_1$, whereas User 1's composite shell power is $\mathsf{P}_1$ in Theorem 2 (`main.tex:253`) and throughout `main.tex:642–662`.
- **Formalization resolution**: `GaussianCodebook.lean` (`user1EffVar`) and `User1Outage.lean` (`user1_infoDensity_eq_sum`, `user1_outage_confusion_bounds`) use $\sigma_i$ as the variance parameter of `gaussianReal` and $\mathsf{P}_1$ in $\bar{\mathsf{C}}_1$ and $\bar{\mathsf{V}}_1$.

## Source & Attribution

- **Title**: *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints*
- **Author(s)**: Marcel Mross, Pin-Hsun Lin, Eduard A. Jorswieck
- **Copyright**: Copyright © 2022 Marcel Mross, Pin-Hsun Lin, Eduard A. Jorswieck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02110 (`arXiv:2202.02110v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Target source**: `main.tex` (`arXiv:2202.02110v2`, 761 compiled lines).
- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical figures**: Section 6 (`main.tex:335–368`) and Figure 1 (`main.tex:325–331`) consist of numerical evaluation curves plotted in `figures/*.pgf` comparing Theorems 1–3 and Corollary 1 against prior schemes. All underlying mathematical formulas and non-convexity results (`singleUserCornerRate`, `time_sharing_fbl_singleUserCorners`, `satoCOpt_lt_gaussianCap`, `heterogeneous_sato_outer_bound`, `earlyDecoding_composite_shell_ratio`) are formalized in Lean 4.
- **Formalization notes**: Five source discrepancies in `arXiv:2202.02110v2` (including two backed by formal counterexamples) are documented and repaired in `## Formalization Notes`.

## Canonical Upstream Carriers

- `EuclideanSpace ℝ (Fin n)`, `ProbabilityTheory.Kernel`, `MeasureTheory.Measure`, `gaussianReal`, `gaussianPDFReal` (Mathlib).
- `PaperLib.Probability.GaussianTail.MillsRatio` (`gaussianQ`, `continuous_gaussianQ`, `hasDerivAt_gaussianQ`, `gaussianQ_le_half_mul_exp_neg_sq_div_two`).
- `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` (`sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div`).
- `PaperLib.Geometry.Sphere.CapVolume` (spherical cap volume/area estimates for `ShellOutputBound`).
- `TauCeti.Probability.Distributions.Gaussian.Quantile` (`quantile_gaussianReal_zero_one`), `TauCeti.Probability.Distributions.Gaussian.ChiSquared`, `TauCeti.Probability.Distributions.Beta.Basic`, `TauCeti.Probability.Distributions.Uniform.Sphere.{Basic,Coordinate,OneDimensional}` (`uniformSphereMeasure`).

## Module Architecture

1. `GaussianFunctions.lean` — `gaussianCap`, `shellDisp`, `iidGaussianDisp`, `gaussianQInv`, monotonicity, and MVT Lipschitz bound (`exists_lipschitz_gaussianQInv`).
2. `Defs.lean` — Product Markov kernels (`kernelPi`), single-letter and block HB-GBC kernels (`awgnSingleKernel`, `hbgbcSingleKernel`, `hbChannelKernel`), `HBCode`, `spcSet`, `ipcSet`, `shellSet`, `compositeShellSet`, error probabilities, `AchievableMessageSizes`, `SecondOrderAchievableRates`.
3. `OuterBoundLemma.lean` — Inclusion-exclusion error identity (`sysErrProb_eq_add_sub_jointErrProb`), `SameMarginals`, **Lemma 1** (`outer_bound_lemma`), physical/stochastical degradedness (`isStochasticallyDegraded_hbgbcSingleKernel`), and finite-blocklength SMP failure (`exists_sameMarginals_achievableMessageSizes_ne`).
4. `InformationSpectrum.lean` — Point-to-point kernels and codes (`P2PCode`), `infoDensityBase2`, Hayashi information-spectrum converse (`hayashi_info_spectrum_converse`), RCU threshold bound (`rcu_threshold_bound`), modified DT bound (**Theorem 4** / `modified_dt_bound`), and Berry–Esseen tail bounds (`berryEsseen_sum_le_bounds`, `berryEsseen_exponential_tail_bound`).
5. `AwgnConverse.lean` — Orthogonal amplitude equalization (`exists_linearIsometryEquiv_const_coord`), AWGN information-density moments, and finite-blocklength single-user AWGN converse (`singleUser_awgn_converse`).
6. `SatoOptimization.lean` — Correlated GBC kernel (`correlatedHbgbcKernel`, `sameMarginals_correlatedHbgbcKernel`), Sato parameters (`hRho`, `cRho1`, `cRho2`, `vRho1`, `vRho2`, `satoCOpt`, `satoVAddOpt`, `satoVOpt`), optimality (`satoCOpt_le_cRho1`), and strict first-order improvement (`satoCOpt_lt_gaussianCap`).
7. `SatoCooperative.lean` — Prefix/suffix projections (`prefixVec`, `suffixVec`), sufficient-statistic factorization at $\rho_1 = \sqrt{h_1 / h_2}$, and cooperative Berry–Esseen outage tail bound (`coop_spc_outage_lower_bound`).
8. `SatoOuterBound.lean` — User-1/2 projection converses, `prefixSpcSet`, counterexample `exists_spcSet_exceeding_m2_singleUser_bound`, **Corollary 1** (`homogeneous_sato_outer_bound`), `cooperative_sato_sum_rate_bound`, **Theorem 1** (`heterogeneous_sato_outer_bound`), and joint witness `heterogeneous_sato_nonvacuity_witness`.
9. `ShellDensity.lean` — Uniform shell measure `shellSphereMeasure`, `shellOutputDensity`, `pOutShell`, exact spherical integral formulas (`shellOutputDensity_one_eq`, `shellOutputDensity_ge_two_eq_integral_Ioo`).
10. `ShellSmallDimBound.lean` — Non-asymptotic shell output density bounds for $n = 1, 2, 3$ with constant $12 < 27\sqrt{\pi/8}$.
11. `ShellOutputBound.lean` — Non-asymptotic shell output density bound for $n \ge 4$ (`shellOutputDensity_ge_four_le`) and unified bound `shellOutputDensity_le_pOutShell`.
12. `CompositeShell.lean` — Block concatenation (`joinVec`), `compositeShellMeasure`, output density factorization, single-shell RN bound, **Lemma 2** (`composite_shell_rn_bound`), $m$-block RN bound (`multiShell_rn_bound`), divergence exponent nonnegativity (`rnExponentF_nonneg`), and asymptotic-evaluation counterexample (`compositeRnApprox_gt_rnConstComposite`).
13. `GaussianCodebook.lean` — I.i.d. Gaussian codebook (`iidGaussianCodebook`), Chebyshev power-violation bound, and effective channel laws for User 1 and User 2 SIC phases.
14. `User1Outage.lean` — Additive information-density formula (`user1_infoDensity_eq_sum`) and Berry–Esseen outage/confusion bounds (`user1_outage_confusion_bounds`).
15. `Sic1Channel.lean` — SIC Phase 1 normalization, prefix RN bound (`sic1_eff_rn_bound`), and Berry–Esseen outage/confusion bounds (`sic1_outage_confusion_bounds`).
16. `Sic2Channel.lean` — SIC Phase 2 exact induced output density equality (`sic2_induced_output_eq_ref`) and Berry–Esseen outage/confusion bounds (`sic2_outage_confusion_bounds`).
17. `RandomCodingDT.lean` — Jointly measurable threshold decoder (`dtDecoder`, `measurable_dtDecoder_uncurry`), single-message DT expectation, and interference law reductions.
18. `EarlyDecodingBounds.lean` — Threshold events (`edUser1Threshold`, `edSic1Threshold`, `edSic2Threshold`) and single-user expected error bounds.
19. `EarlyDecodingDT.lean` — Simultaneous superposition random-coding DT achievability bound (`earlyDecoding_fe_dt_bound`).
20. `EarlyDecoding.lean` — Exact quadratic equivalence (`ed_symbols_iff_quadratic`), **Theorem 2** (`earlyDecoding_composite_shell`, `earlyDecoding_composite_shell_ratio`), and joint witness `earlyDecoding_nonvacuity_witness`.
21. `TimeSharing.lean` — Time-sharing formulas (`timeSharingRate_eq_sqrt`), sub-convexity (`timeSharingRate_le_convexComb`), **Theorem 3** (`time_sharing_fbl`, `time_sharing_fbl_singleUserCorners`), and joint witness `time_sharing_nonvacuity_witness`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 2.1 (`L118`): $\mathsf{C}, \mathsf{V}, \mathsf{V}_{\mathrm{G}}, Q^{-1}$ | `gaussianCap`, `shellDisp`, `iidGaussianDisp`, `gaussianQInv` | `GaussianFunctions` |
| Sec. 2.2 (Eqs. (1)–(4), `L121–158`) | `hbgbcSingleKernel`, `hbChannelKernel`, `HBCode`, `spcSet`, `ipcSet`, `AchievableMessageSizes`, `SecondOrderAchievableRates` | `Defs` |
| Sec. 3.1 (Eq. (6), `L163–168`) | `sysErrProb_eq_add_sub_jointErrProb`, `SameMarginals`, `exists_sameMarginals_achievableMessageSizes_ne` | `OuterBoundLemma` |
| Lemma 1 (Eq. (7), `L171–177, 373–386`) | `outer_bound_lemma`, `secondOrderAchievableRates_subset_of_sameMarginals` | `OuterBoundLemma` |
| Theorem 1 (Eqs. (8)–(9), `L180–196, 388–485`) | `heterogeneous_sato_outer_bound`, `hb_user1_rate_converse`, `hb_user2_rate_converse`, `cooperative_sato_sum_rate_bound`, `exists_spcSet_exceeding_m2_singleUser_bound` | `SatoOuterBound` |
| Corollary 1 (Eq. (13), `L202–207`) | `achievableMessageSizes_mono_n₂`, `homogeneous_sato_outer_bound` | `SatoOuterBound` |
| Sec. 3.2 First-order gain (`L210–218`) | `satoCOpt_lt_gaussianCap`, `satoCOpt_le_cRho1` | `SatoOptimization` |
| Sec. 4.1 (`L226–236`, `L503–522`): $\mathcal{S}^{(n)}(\mathsf{P}), \mathcal{S}^{(n_2, n_1)}(\mathsf{P}), P^{\mathrm{Unif}}_{\mathcal{S}^{(n_2, n_1)}(\mathsf{P})}$ | `shellSet`, `compositeShellSet`, `shellSphereMeasure`, `compositeShellMeasure` | `Defs`, `ShellDensity`, `CompositeShell` |
| Theorem 2 (Eq. (18), `L240–256, 535–665`) | `earlyDecoding_composite_shell`, `earlyDecoding_composite_shell_ratio`, `ed_symbols_iff_quadratic`, `earlyDecoding_fe_dt_bound` | `EarlyDecoding`, `EarlyDecodingDT` |
| Lemma 2 & Remark (Eq. (62), `L267–274, 527–532, 668–755`) | `composite_shell_rn_bound`, `multiShell_rn_bound`, `rnExponentF_nonneg`, `compositeRnApprox_gt_rnConstComposite` | `CompositeShell` |
| Sec. 5.1 (`L280–282`): stochastical degradedness | `IsPhysicallyDegraded`, `IsStochasticallyDegraded`, `isStochasticallyDegraded_hbgbcSingleKernel` | `OuterBoundLemma` |
| Theorem 3 & Fig. 1 (`L285–324`) | `timeSharingRate_eq_sqrt`, `timeSharingRate_le_convexComb`, `time_sharing_fbl`, `time_sharing_fbl_singleUserCorners` | `TimeSharing` |
| App. B (Eq. (41), `L421–428`): Hayashi information-spectrum converse | `hayashi_info_spectrum_converse`, `berryEsseen_sum_le_bounds`, `berryEsseen_exponential_tail_bound` | `InformationSpectrum` |
| App. C.1, Theorem 4 (Eq. (55), `L491–500, 595–598`): modified DT bound | `modified_dt_bound`, `rcu_threshold_bound` | `InformationSpectrum` |

## Joint Non-Vacuity Witnesses

- `heterogeneous_sato_nonvacuity_witness` (`SatoOuterBound.lean`): constructs an explicit antipodal `(2, 1)` HB-GBC code on the strictly heterogeneous channel `(h₁, h₂) = (4, 8)`, `p = 1 / 2`, `P = 1`, `ε = 1 / 8`, jointly witnessing membership in both `spcSet` and `prefixSpcSet` achievable message-size sets and all four inequalities of Theorem 1.
- `earlyDecoding_nonvacuity_witness` (`EarlyDecoding.lean`): instantiates `(h₁, h₂) = (1, 2)`, `(P₁, P₂) = (1, 2)`, `δ = 1`, `p = 1`, `ε = 1 / 4`, `ε₁ = ε_sic1 = ε_sic2 = 1 / 12`, jointly satisfying all hypotheses of `earlyDecoding_composite_shell_ratio` with `2 ≤ M₁, M₂` and achieving `(M₁, M₂)` under `ipcSet`.
- `time_sharing_nonvacuity_witness` (`TimeSharing.lean`): witnesses `0 < singleUserCornerRate 10 (1 / 4) 100` and strict non-convexity of the symmetric single-user corner time-sharing region.
- `exists_sameMarginals_achievableMessageSizes_ne` (`OuterBoundLemma.lean`): exhibits concrete 1-bit correlated vs. anti-correlated kernels `W, V` with `SameMarginals W V` whose `(1, 1)` achievable message-size sets at `ε = 1 / 2` differ.
