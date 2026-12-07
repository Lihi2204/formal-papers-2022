# Information-Energy Regions in the Finite Block-Length Regime with Finite Channel Inputs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`propext`, `Classical.choice`, `Quot.sound` only; verified under standard Lean axioms) of `SIETjournalv10_nocolor.tex` (`arXiv:2211.05873v2`; compiled TeX title: *On the Trade-offs Between Information and Energy Transmission in the Finite Block-Length Regime with Finite Channel Inputs*).

## Source & Attribution

- **Title**: *Information-Energy Regions in the Finite Block-Length Regime with Finite Channel Inputs* (compiled source title: *On the Trade-offs Between Information and Energy Transmission in the Finite Block-Length Regime with Finite Channel Inputs*)
- **Author(s)**: Sadaf Ul Zuhra, Samir M. Perlaza, H. Vincent Poor, Mikael Skoglund
- **Copyright**: Copyright © 2022 Sadaf Ul Zuhra, Samir M. Perlaza, H. Vincent Poor, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05873 (`arXiv:2211.05873v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All formal definitions, theorems, lemmas, and corollaries in Sections 2–4 and Appendices A–E of `arXiv:2211.05873v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All paper-specific declarations live under `namespace Papers.arxiv_2211_05873`, re-exported via [`Papers/arxiv_2211_05873.lean`](Papers/arxiv_2211_05873/).

- **Formalized scope**:
  - **Section 2 (`SystemModel.lean`)**: `(n, M, \mathcal{X}, P)`-codes, empirical codeword and average code types (`PMF` and real-valued), constant-composition codes, exact multinomial type-class cardinality, complex AWGN channel law and Gaussian density, MAP decoding sets, decoding error probability (DEP), non-linear harvested energy and energy outage probability (EOP), `(n, M, \mathcal{X}, P, \epsilon, B, \delta)`-codes (`NmEDCode`), and a concrete non-degenerate intended-domain witness (`nonempty_nmEDCode_witness`).
  - **Section 3 (`Impossibility.lean`)**: Tie-broken MAP optimality (`avgDEP_mapPartitionCode_le`), pairwise Gaussian Q-function tail bound, DEP impossibility bounds for `M ≤ 2` and repaired `M ≥ 2`, multinomial and Stirling–Robbins entropy rate bounds, EOP impossibility bounds, sorted energy-level threshold bounds, and explicit Lean counterexamples for the compiled statement discrepancies.
  - **Section 4 & Appendices A–E (`CircleConstellation.lean`, `CircleGeometryRates.lean`, `Achievability.lean`)**: Concentric circular constellations (`CircleConstellation`) with disjoint closed symbol decoding disks (`disjoint_symbolDisk`), circular code families (`CircleCodeFamily`, `CircleEDCode`), closed-form product-box DEP and radius lower bounds, circle-intersection central-angle geometry (`Fig. 1` / , Appendix A), per-layer symbol bounds (`lemma_lc`), rate bounds and uniform-type rate maximization (Appendix D), EOP and sharp energy-threshold bounds, outer-layer energy dominance (Appendix E), global rotation and per-layer phase-shift invariance (Appendices B–C), the achievable region theorem (`theorem_achievable_region`), concrete intended-domain witness (`nonempty_circleEDCode_witness`), and general tuple realizability (`exists_circleCode_achieving`).
  - **Section 5**: Illustrates the trade-offs and bounds from Sections 3–4 through numerical plots and comparative commentary. The underlying theoretical bounds and extremal behaviors are formalized in Sections 3–4; numerical plot generation is not formalized separately.

- **Explicit routine formalization hypotheses**:
  - Distinct messages are required to receive distinct codewords (`codeword_injective`) and decoding regions are required to be Lebesgue measurable (`decodingSet_measurable`), matching `M ≤ L^n` and integration in Section 2.
  - Energy harvester coefficients `k₁, k₂` are modeled generically as arbitrary positive reals (`0 < k₁`, `0 < k₂`), matching Theorems 4.1 and Lemmas 4.10–4.11.
  - Closed decoding disks in `CircleConstellation` require strict separation inequalities (`r_{c_1} + r_{c_2} < A_{c_1} - A_{c_2}` for `c₁ < c₂` and `r_c < A_c \sin(\pi / L_c)` for `2 ≤ L_c`) to ensure disjointness at disk boundaries (`disjoint_symbolDisk`).
  - The per-layer symbol bound `lemma_lc` (and downstream `lemma_achievable_R_new`, `theorem_achievable_region`) includes the real `arcsin` domain guard `K.L c = 1 → K.r c ≤ 2 * K.A c` (automatically satisfied whenever `2 ≤ K.L c` by `intraLayer_sep`).
  - The Stirling–Robbins entropy rate bound `infoRate_le_entropy_stirling` restricts symbol sums and the symbol count to the positive-weight support `codeTypeSupport C.toNmCode = {x ∈ C.X | 0 < P_{\mathscr{C}}(x)}` so that `\log\sqrt{2\pi P_{\mathscr{C}}(x)}` and Robbins' factorial bound (`n P_{\mathscr{C}}(x) \geq 1`) are well-defined (`infoRate_le_entropy_stirling_of_pos` provides the full-alphabet bound when `0 < P_{\mathscr{C}}(x)` holds for every `x \in \mathcal{X}`).

Where the compiled source contains statement discrepancies (see [Formalization Notes](#formalization-notes)), each affected claim is paired with both a compiling Lean counterexample on genuine intended-domain carriers and a repaired theorem.

## Module Overview & Source Correspondence

| Module | Paper Section / Labels | Main Lean Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2211_05873.lean`](Papers/arxiv_2211_05873/) | Umbrella re-export (`arXiv:2211.05873v2`) | Re-exports all five modules below |
| [`SystemModel.lean`](Papers/arxiv_2211_05873/SystemModel.lean) | Sec. 2 | `NmCode`, `codewordTypePMF`, `codeTypePMF`, `IsConstantComposition`, `card_typeClassFinset_eq_multinomial`, `infoRate`, `channelMeasure`, `channelPDFReal`, `avgDEP`, `codewordEnergy`, `avgEOP`, `NmEDCode`, `nonempty_nmEDCode_witness` |
| [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean) | Sec. 3 (–) | `mapPartitionCode`, `avgDEP_mapPartitionCode_le`, `two_mul_gaussianQ_le_codewordDEP_add`, `impossibleDEP_of_M_le_two`, `impossibleDEP_of_two_le_M`, `infoRate_le_logb_multinomial_and_card`, `infoRate_le_entropy_stirling`, `eop_impossibility_bound`, `eop_impossibility_homogeneous`, `energy_bound_of_delta_lt`, plus counterexamples |
| [`CircleConstellation.lean`](Papers/arxiv_2211_05873/CircleConstellation.lean) | Sec. 4 | `CircleConstellation`, `disjoint_symbolDisk`, `interLayer_sep_erratum_sign_flip`, `CircleCodeFamily`, `CircleEDCode`, `avgDEP_circle`, `lemma_radius`, `cor_radius_homogeneous`, `corollary_radius`, `nonempty_circleEDCode_witness` |
| [`CircleGeometryRates.lean`](Papers/arxiv_2211_05873/CircleGeometryRates.lean) | Sec. 4, Fig. 1, App. A & D | `constellationUpperPoint`, `constellationLowerPoint`, `angle_S_O_T_add_angle_T_O_U`, `angle_S_O_U`, `lemma_lc`, `lemma_achievable_R_new`, `lemma_achievable_R`, `fullCircleCodeFamily`, `lemma_rate_max_repaired`, plus counterexamples |
| [`Achievability.lean`](Papers/arxiv_2211_05873/Achievability.lean) | Sec. 4, App. B, C & E (, –) | `avgEOP_circle_eq`, `lemma_achievable_EOP`, `lemma_amplitude_c`, `lemma_B_achievable`, `lemma_max_energy`, `lemma_alpha_immaterial_strong`, `lemma_alpha_immaterial`, `theorem_achievable_region`, `exists_circleCode_achieving`, plus counterexamples |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2211_05873'
```

## Formalization Notes

All entries below concern compiled statements and proofs in `SIETjournalv10_nocolor.tex` (`arXiv:2211.05873v2`, preceding `\end{document}` at line 1842). In `SIETjournalv10_nocolor.tex` (via `Perlaza.sty`), `theorem`, `lemma`, and `corollary` share a single section-scoped counter (`\numberwithin{theorem}{section}`). Every item is accompanied by a compiling Lean 4 counterexample on valid `(n, M, \mathcal{X}, P, \epsilon, B, \delta)`-codes (or circular constellations) and a proved repaired theorem inside `namespace Papers.arxiv_2211_05873`.

---

### 1. Theorem 3.1 (, Eq. `\eqref{EqboundDEP}`, lines 541–616)

- **Source statement**: For a constant-composition `(n, M, \mathcal{X}, P, \epsilon, B, \delta)`-code, Theorem 3.1 states
  $$\epsilon \geq (M - 1) \mathrm{Q}\!\left(\sqrt{\frac{\sum_{\ell=1}^L n P_{\mathscr{C}}(x^{(\ell)}) \lvert x^{(\ell)} - \bar{x}^{(\ell)}\rvert^2}{2\sigma^2}}\right).$$
- **Discrepancy**: In the proof (`\eqref{Eq663}`, line 558), the error event `\{\boldsymbol{Y} \notin \mathcal{D}_i\}` is expanded as the sum `\sum_{j \neq i} \Pr(\lvert \boldsymbol{Y} - \boldsymbol{u}(j)\rvert^2 < \lvert \boldsymbol{Y} - \boldsymbol{u}(i)\rvert^2 \mid \boldsymbol{u}(i))`. Because those pairwise dominance events are not mutually disjoint for `M \geq 3`, summing them yields a union upper bound rather than an exact identity or lower bound; the `(M - 1)` multiplier fails when `M \geq 3` (and can exceed `1`).
- **Lean counterexample**: `exists_counterexample_impossibleDEP_three_le_M` in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean) exhibits a constant-composition `(n = 3, M = 3, \mathcal{X} = \{0, 1/10\}, P = 1)` MAP-decoded code with `\sigma = 1` where `\epsilon \leq 2/3 < (3 - 1) \mathrm{Q}(\sqrt{3/200})`.
- **Repaired theorems**: `impossibleDEP_of_M_le_two` (preserving the `(M - 1)` factor when `M \leq 2`) and `impossibleDEP_of_two_le_M` (holding for all `M \geq 2` without the `(M - 1)` factor) in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean).

---

### 2. Lemma 3.2 (, Eq. `\eqref{EqRbound}`, lines 622–650)

- **Source statements**:
  1. Lemma 3.2 asserts `R(\mathscr{C}) = \frac{1}{n}\log_2\!\left(\frac{n!}{\prod_{\ell=1}^L (n P_{\mathscr{C}}(x^{(\ell)}))!}\right) \leq \log_2 L` for every constant-composition code `\mathscr{C}`.
  2. Lines 647–650 immediately following the proof state that equality `R(\mathscr{C}) = \log_2 L` holds when `P_{\mathscr{C}}(x) = 1/L` for all `x \in \mathcal{X}`.
- **Discrepancies**:
  1. The multinomial expression equals the cardinality of the constant-composition type class, which gives an upper bound `M \leq n! / \prod_{\ell=1}^L (n P_{\mathscr{C}}(x^{(\ell)}))!` rather than an equality for arbitrary constant-composition codes; any proper sub-codebook of a type class has strictly smaller rate.
  2. Even a constant-composition code that saturates its type class and has uniform average type `P_{\mathscr{C}}(x) = 1/L` satisfies `R(\mathscr{C}) < \log_2 L` whenever `L \geq 2`, because the multinomial coefficient is strictly less than `L^n`.
- **Lean counterexamples**:
  - `exists_counterexample_infoRate_strict_lt_multinomial` (`n = 4, M = 2, \mathcal{X} = \{0, 1\}`, composition `(2, 2)`, giving `R = 1/4 < (\log_2 6)/4`).
  - `exists_counterexample_uniform_type_strict_lt_logb_card` (`n = 4, M = 6, \mathcal{X} = \{2, -1\}`, uniform type `1/2`, saturating its type class, giving `R = (\log_2 6)/4 < \log_2 2 = 1`).
- **Repaired theorems**: `infoRate_le_logb_multinomial_and_card`, `infoRate_eq_logb_multinomial_iff`, and `infoRate_eq_logb_multinomial_of_card_eq` in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean).

---

### 3. Theorem 3.5 (, Eq. `\eqref{EqboundEOP}`, lines 753–777)

- **Source statement**: Claims that every constant-composition `(n, M, \mathcal{X}, P, \epsilon, B, \delta)`-code satisfies `\delta = \mathds{1}_{\{e_{\mathscr{C}} < B\}}`.
- **Discrepancy**: Definition 2.3 (, `\eqref{eq:delta}`, line 493) imposes the inequality `\theta(\mathscr{C}, B) \leq \delta`, not equality. For a constant-composition code, `\theta(\mathscr{C}, B) = \mathds{1}_{\{e_{\mathscr{C}} < B\}} \in \{0, 1\}`, so when `e_{\mathscr{C}} \geq B` any `\delta \in (0, 1]` satisfies `\theta(\mathscr{C}, B) = 0 < \delta` while failing equality.
- **Lean counterexample**: `exists_counterexample_eop_homogeneous_strict` in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean) (`n = 2, M = 2, \mathcal{X} = \{1, -1\}, B = 1, \delta = 1/2`, giving `e_{\mathscr{C}} = 4 \geq B` and `\mathds{1}_{\{e_{\mathscr{C}} < B\}} = 0 < 1/2 = \delta`).
- **Repaired theorems**: `eop_impossibility_homogeneous` (`1_{e_{\mathscr{C}} < B} \leq \delta`) and `eop_impossibility_homogeneous_eq_iff` in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean).

---

### 4. Lemma 3.6 (, Eq. `\eqref{EqConverseB}` and `\eqref{Eq40b}`, lines 783–837)

- **Source statement**: For any `(n, M, \mathcal{X}, P, \epsilon, B, \delta)`-code with distinct sorted codeword energy levels `0 < \bar{e}_1 < \cdots < \bar{e}_{M'}` and counts `y_j`, Lemma 3.6 states `B \leq \bar{e}_j` whenever `\delta \leq (\sum_{k=1}^j y_k) / M` (and similarly `B \leq e_i` if `\delta \leq i/M` in `\eqref{Eq40b}`).
- **Discrepancy**: The proof step at line 808 claims that at most `y_1` codewords having energy `< B` is possible only if `B \leq \bar{e}_1`. When `\delta = (\sum_{k=1}^j y_k) / M` and `j < M'`, choosing `\bar{e}_j < B \leq \bar{e}_{j+1}` produces an achieved EOP `\theta(\mathscr{C}, B) = (\sum_{k=1}^j y_k) / M = \delta`, satisfying `\theta(\mathscr{C}, B) \leq \delta` while violating `B \leq \bar{e}_j`. Strict inequality `\delta < (\sum_{k=1}^j y_k) / M` is needed.
- **Lean counterexample**: `exists_counterexample_lemmaBnew_at_equality` in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean) (`n = 2, M = 2, \mathcal{X} = \{1, 2\}`, codewords `![1, 1]` and `![2, 2]` with `k_1 = k_2 = 1` giving energies `4` and `40`, `B = 5`, `\delta = 1/2 = y_1 / M`, yet `\bar{e}_1 = 4 < 5 = B`).
- **Repaired theorems**: `energy_bound_of_delta_lt` and `energy_bound_of_strictMono_of_delta_lt` (requiring strict `<`) in [`Impossibility.lean`](Papers/arxiv_2211_05873/Impossibility.lean).

---

### 5. Section 4.1, Eq. `\eqref{EqAmplitudesDifference}` (line 942)

- **Source statement**: Writes `A_{c+1} - A_c \geq r_{c+1} + r_c` for inter-layer separation.
- **Discrepancy**: Eq. `\eqref{EqAmplitudesOrder}` (line 884) orders layer amplitudes strictly decreasingly (`A_1 > A_2 > \cdots > A_C`) and decoding radii are positive (`r_c > 0`). Thus `A_{c+1} - A_c < 0 < r_{c+1} + r_c`, reversing the intended sign `A_c - A_{c+1} > r_c + r_{c+1}` (strictly separating closed decoding disks).
- **Lean verification**: `interLayer_sep_erratum_sign_flip` in [`CircleConstellation.lean`](Papers/arxiv_2211_05873/CircleConstellation.lean) proves `\neg (K.r c₂ + K.r c₁ \leq K.A c₂ - K.A c₁)` for every `CircleConstellation` whenever `c₁ < c₂`, while `nonempty_circleEDCode_witness` exhibits a multi-layer constellation satisfying `K.r c₁ + K.r c₂ < K.A c₁ - K.A c₂` and disjoint closed decoding disks (`disjoint_symbolDisk`).

---

### 6. Lemma 4.8 (, Eq. `\eqref{Eq174b}`, lines 1282–1317)

- **Source statement**: Claims exact equality `R(\mathscr{C}) = \frac{1}{n}\log_2\!\left(\frac{n!}{\prod_{c=1}^C ((n p_c / L_c)!)^{L_c}}\right)` for any constant-composition code `\mathscr{C}` in the circular family `\mathsf{C}(C, \boldsymbol{A}, \boldsymbol{L}, \boldsymbol{\alpha}, \boldsymbol{p}, \boldsymbol{r})`.
- **Discrepancy**: As in Lemma 3.2, the multinomial expression counts the full constant-composition layer-uniform type class, which gives an upper bound `R(\mathscr{C}) \leq \cdots` rather than equality for proper sub-codebooks.
- **Lean counterexample**: `exists_counterexample_achievableR_strict` in [`CircleGeometryRates.lean`](Papers/arxiv_2211_05873/CircleGeometryRates.lean) constructs a constant-composition layer-uniform `CircleEDCode` (`C = 1, L = [2], n = 4, M = 2`) with `R = 1/4 < (\log_2 6)/4`.
- **Repaired theorems**: `lemma_achievable_R` (`≤` bound) and `lemma_achievable_R_eq` (equality when `F` saturates the type class) in [`CircleGeometryRates.lean`](Papers/arxiv_2211_05873/CircleGeometryRates.lean).

---

### 7. Lemma 4.9 (, lines 1320–1335; Appendix D , lines 1757–1775)

- **Source statement**: States that a circular code `\mathscr{C}'` with layer frequencies `p_c = L_c / L` maximizes the information rate `R(\mathscr{C}') \geq R(\mathscr{C})` among all codes `\mathscr{C}` in `\mathsf{C}(C, \boldsymbol{A}, \boldsymbol{L}, \boldsymbol{\alpha}, \boldsymbol{p}, \boldsymbol{r})` identical to `\mathscr{C}'` except for `\boldsymbol{p}`. Appendix D (, line 1765) derives `M = L^n` from `P_{\mathscr{C}'}(x_c^{(\ell)}) = 1/L`.
- **Discrepancy**: Specifying the average symbol frequencies `p_c = L_c / L` (even together with layer-uniformity) does not force the codebook size `M'` to equal `L^n`; a proper sub-codebook can have `p_c = L_c / L` and layer-uniformity while having strictly smaller `M'` and strictly smaller rate than another valid code on the same constellation and channel parameters.
- **Lean counterexample**: `exists_counterexample_rateMax_subcodebook` in [`CircleGeometryRates.lean`](Papers/arxiv_2211_05873/CircleGeometryRates.lean) constructs two valid `CircleEDCode`s `E', E` with identical constellation (`C = 2, L = [2, 2], A = [2, 1], r = [1/4, 1/4]`), block length `n = 4`, and `(\sigma, k_1, k_2, \epsilon, B, \delta)` where `E'` satisfies `p_c = L_c / L` and layer-uniformity yet `M' = 2` (`R(E') = 1/4`) while `M = 4` (`R(E) = 1/2`).
- **Repaired theorem**: `lemma_rate_max_repaired` (requiring `F'.M = K.totalSymbols ^ F'.n`, realized by `fullCircleCodeFamily`) in [`CircleGeometryRates.lean`](Papers/arxiv_2211_05873/CircleGeometryRates.lean).

---

### 8. Lemma 4.11 (, lines 1392–1415)

- **Source statement**: Claims equality `\delta = \mathds{1}_{\{(k_1 \sum_{c=1}^C n p_c A_c^2 + k_2 \sum_{c=1}^C n p_c A_c^4) < B\}}` for any constant-composition circular code `\mathscr{C}`.
- **Discrepancy**: As in Theorem 3.5, `\eqref{eq:delta}` gives `\theta(\mathscr{C}, B) \leq \delta`, so `1_{e_{\mathscr{C}} < B} \leq \delta` holds in general while equality fails whenever `1_{e_{\mathscr{C}} < B} = 0 < \delta`.
- **Lean counterexample**: `exists_counterexample_amplitudeC_strict` in [`Achievability.lean`](Papers/arxiv_2211_05873/Achievability.lean) (`C = 2, L = [2, 2], n = 4, M = 2, A = [2, 1], B = 1, \delta = 1/2`).
- **Repaired theorems**: `lemma_amplitude_c` (`≤` bound) and `lemma_amplitude_c_eq_of_avgEOP_eq` in [`Achievability.lean`](Papers/arxiv_2211_05873/Achievability.lean).

---

### 9. Lemma 4.12 (, Eq. `\eqref{EqBAchievable}`, lines 1419–1437)

- **Source statement**: Claims `B \leq \bar{e}_j` for any circular code whenever `\delta \leq (\sum_{k=1}^j y_k) / M` (additionally, line 1435 in the proof omits the coefficient `k_1` before the first sum).
- **Discrepancy**: As in Lemma 3.6, the bound fails at the equality boundary `\delta = (\sum_{k=1}^j y_k) / M` whenever `j < M'`; strict inequality `\delta < (\sum_{k=1}^j y_k) / M` is required.
- **Lean counterexample**: `exists_counterexample_B_achievable_boundary` in [`Achievability.lean`](Papers/arxiv_2211_05873/Achievability.lean) (`C = 2, L = [2, 2], n = 2, M = 2, A = [2, 1], B = 10, \delta = 1/2 = y_1 / M`, `\bar{e}_1 = 4 < 10 = B`).
- **Repaired theorem**: `lemma_B_achievable` (requiring strict `<`) in [`Achievability.lean`](Papers/arxiv_2211_05873/Achievability.lean).
