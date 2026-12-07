# A Normal Approximation for Joint Frequency Estimation under Local Differential Privacy (`arXiv:2205.11121v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Carette, *A normal approximation for joint frequency estimatation under Local Differential Privacy* (`arXiv:2205.11121v2`, source file `XTable_mathModel.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled text of Thomas Carette,
*A normal approximation for joint frequency estimatation under Local Differential Privacy*
(`arXiv:2205.11121v2`, staged file `XTable_mathModel.tex`, compiled
lines 1–1222 stopping at `\end{document}`; uncompiled post-`\end{document}` lines 1225–1313 are
excluded), together with compiling Lean 4 counterexamples on genuine carriers satisfying all standing
assumptions of the paper and amended identities in
[`ProtocolBridgeAndValidation.lean`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean),
[`Errata.lean`](Papers/arxiv_2205_11121/Errata.lean), [`TMDHEstimators.lean`](Papers/arxiv_2205_11121/TMDHEstimators.lean), and
[`PaperLib/InformationTheory/LocalDifferentialPrivacy/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean).

### 1. Open Simplex $0 < p < q < 1$ Forms a Semigroup, Not a Monoid (Section 2.2, lines 180–186)

- **Source location and statement (`XTable_mathModel.tex`, lines 180–186)**:
  Section 2.2 states: *"Note that when $0 < p < q < 1$, the space of $\mathbf{R}_{p,q}$ form a
  monoid with the composition operation $\circ$, i.e. it forms an algebra which has all the
  properties of a group except for the inversion"*, listing completeness, identity $\mathbf{R}_{0,1}$,
  and associativity immediately below.
- **Note**:
  Under sequential Markov-kernel composition `compKernel`, the identity kernel $\mathbf{R}_{0,1}$
  has parameters $(0, 1)$, which lie on the boundary of $[0,1]^2$ rather than in the strict open
  simplex $0 < p < q < 1$. Hence $\{\mathbf{R}_{p,q} \mid 0 < p < q < 1\}$ is a subsemigroup under
  composition (associative and closed), while the closed square $\{\mathbf{R}_{p,q} \mid p, q \in
  [0,1]\}$ (or $\{0 < p < q < 1\} \cup \{\mathbf{R}_{0,1}\}$) forms a monoid.
- **Compiling counterexample**:
  [`erratum_rr_open_interior_no_identity`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) proves that for every
  `0 < p < q < 1`, there exist no `p', q'` with `0 < p' < q' < 1` such that
  `compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') = randomizedResponseKernel p q`,
  and [`erratum_rr_unique_right_identity`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) proves that among all
  parameters `p', q' ∈ [0, 1]`, the unique right identity is `p' = 0, q' = 1`.
- **Amended formalization**:
  [`randomizedResponseKernel_Ioo_closed`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean)
  establishes closure of the strict open simplex $0 < p < q < 1$ under composition, and
  [`compKernel_randomizedResponseKernel_id_left`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean),
  [`compKernel_randomizedResponseKernel_id_right`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean),
  and [`compKernel_randomizedResponseKernel_assoc`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean)
  establish the monoid laws on the full $[0,1]^2$ kernel family with unit
  `randomizedResponseKernel 0 1`.

### 2. Symmetry Is Sufficient, Not Necessary, for Commutativity of Binary Randomized Response (Section 2.2, lines 187–188)

- **Source location and statement (`XTable_mathModel.tex`, lines 187–188)**:
  Section 2.2 states: *"Note also that we need both $p = 1 - q$ and $p' = 1 - q'$ to have
  commutativity between the composition of two randomized response functions."*
- **Note**:
  Symmetry ($p = 1 - q$ and $p' = 1 - q'$) is sufficient for $\mathbf{R}_{p,q}$ and
  $\mathbf{R}_{p',q'}$ to commute, but it is not necessary. Sequential composition gives
  $\mathbf{R}_{p,q} \circ \mathbf{R}_{p',q'} = \mathbf{R}_{p(q'-p')+p',\, q(q'-p')+p'}$, so
  commutativity holds if and only if $p(1 - q') = p'(1 - q)$. Geometrically, two asymmetric kernels
  commute whenever $(1 - p, q)$ and $(1 - p', q')$ share the same fixed-point ratio (equivalently,
  identical stationary distribution).
- **Compiling counterexample**:
  [`erratum_rr_comm_non_symmetric_witness`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) exhibits the genuine
  strict-interior asymmetric kernels `(p, q) = (1 / 5, 3 / 5)` and `(p', q') = (1 / 4, 1 / 2)`
  (satisfying $0 < p < q < 1$, $0 < p' < q' < 1$, $p \ne 1 - q$, $p' \ne 1 - q'$, and
  $(p, q) \ne (p', q')$) and proves that
  `compKernel (randomizedResponseKernel (1 / 5) (3 / 5)) (randomizedResponseKernel (1 / 4) (1 / 2))`
  equals the reverse composition.
- **Amended formalization**:
  [`compKernel_randomizedResponseKernel_comm_iff`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean)
  proves the exact equivalence
  `compKernel (randomizedResponseKernel p' q') (randomizedResponseKernel p q) = compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') ↔ p * (1 - q') = p' * (1 - q)`,
  from which the paper's symmetric case is recovered as the sufficient condition
  [`compKernel_randomizedResponseKernel_comm_of_symm`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean).

### 3. Product-to-Difference Identity in SBS Covariance Proof (Appendix B.3, equation at line 803)

- **Source location and statement (`XTable_mathModel.tex`, lines 794–804)**:
  In the proof of Lemma B.2, after establishing
  $V(\mathbf{c}_{\mathcal{J}}, \mathbf{c}_{\mathcal{J}'}) / N = - p_{\mathcal{J}} p_{\mathcal{J}'} + p_{\mathcal{J} \cup \mathcal{J}'}$,
  line 803 writes:
  $$p_{\mathcal{J}} p_{\mathcal{J}'} = p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'}).$$
- **Note**:
  The intended independent-product factorization is
  $p_{\mathcal{J}} p_{\mathcal{J}'} = p_{\mathcal{J} \cup \mathcal{J}'} p_{\mathcal{J} \cap \mathcal{J}'}$,
  from which $p_{\mathcal{J} \cup \mathcal{J}'} - p_{\mathcal{J}} p_{\mathcal{J}'} = p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'})$
  follows; the right-hand side of line 803 instead states the covariance expression itself.
- **Compiling counterexample**:
  [`erratum_sbs_cov_product_identity_witness`](Papers/arxiv_2205_11121/Errata.lean) exhibits a two-column SBS with
  strict-interior probabilities `p 0 = 1 / 3`, `p 1 = 1 / 2` (`0 < p i < 1`) and `J = J' = {0}`,
  proving `(∏ j ∈ J, p j) * (∏ j ∈ J', p j) ≠ (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j)`
  ($1/9 \ne 2/9$), while also checking the true factorization and zero covariance on disjoint
  columns.
- **Amended formalization**:
  [`erratum_sbs_cov_product_identity_eq`](Papers/arxiv_2205_11121/Errata.lean) proves
  $p_{\mathcal{J}} p_{\mathcal{J}'} = p_{\mathcal{J} \cup \mathcal{J}'} p_{\mathcal{J} \cap \mathcal{J}'}$
  and $p_{\mathcal{J} \cup \mathcal{J}'} - p_{\mathcal{J}} p_{\mathcal{J}'} = p_{\mathcal{J} \cup \mathcal{J}'}(1 - p_{\mathcal{J} \cap \mathcal{J}'})$
  for all column subsets, and [`sbs_coocc_covariance`](Papers/arxiv_2205_11121/SBSAndPMDH.lean) proves the target Lemma B.2
  in full.

### 4. Spurious Sign Factor $(-1)^{|\mathcal{S}'|}$ in Intermediate TMDH Variance Sum (Appendix C.2, lines 1111–1131)

- **Source location and statement (`XTable_mathModel.tex`, lines 1105–1147)**:
  In the proof of Theorem 3.6, the inner sum over
  $\mathcal{S}' \subseteq \mathcal{S} \subseteq \mathcal{J}_\cup$ has coefficient
  $(-1)^{|\mathcal{S}| - |\mathcal{S}'|}$. When substituting $|\mathcal{S}| = |\mathcal{S}'| + s_\cap + s_\Delta$
  (for $s_\cap = |\mathcal{S} \cap \mathcal{J}_\cap \setminus \mathcal{S}'|$ and
  $s_\Delta = |\mathcal{S} \cap \mathcal{J}_\Delta \setminus \mathcal{S}'|$), the exponent in
  line 1115 is written as $(-1)^{|\mathcal{S}'| + s_\cap + s_\Delta}$ instead of
  $(-1)^{s_\cap + s_\Delta}$. Consequently, lines 1120 and 1127 carry an extra factor
  $(-1)^{|\mathcal{S}'|}$, which is omitted again in lines 1136–1147.
- **Note**:
  Because $|\mathcal{S}| - |\mathcal{S}'| = s_\cap + s_\Delta$, no $(-1)^{|\mathcal{S}'|}$ sign
  factor occurs in the inner sum. Whenever $|\mathcal{S}'|$ is odd and the closed form is
  nonzero, lines 1120 and 1127 differ from the actual inner sum (and from line 1136) by a sign $-1$.
- **Compiling counterexample**:
  [`erratum_appendix_t_var_sign_ne_witness`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) (together with
  [`erratum_appendix_t_var_sign_witness`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean)) proves for
  `J = J' = S' = ({0} : Finset (Fin 1))` and genuine strict-interior protocol parameters
  `p = 1 / 10`, `q = 4 / 5` (`0 < p < q < 1`) that `appendixTVarLine1120Expr = -appendixTVarTrueInnerSum`,
  `appendixTVarLine1120Expr ≠ appendixTVarTrueInnerSum` ($-1/10 \ne 1/10$), and
  `appendixTVarLine1136Factor = appendixTVarTrueInnerSum`.
- **Amended formalization**:
  [`appendix_t_var_inner_sum_eq`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) proves both the exact
  inner-sum identity `appendixTVarTrueInnerSum = appendixTVarLine1136Factor` (matching
  [`pmdhPlugInCov_inner_sum`](Papers/arxiv_2205_11121/TMDHEstimators.lean) and line 1136) and the exact relation
  `appendixTVarLine1120Expr = (-1) ^ S'.card * appendixTVarTrueInnerSum`. Theorem 3.6
  is proved in [`tmdhCovSandwich_eq_tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean) and
  [`pmdh_cov_tmdhEstimator_eq_integral_tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean).

### 5. Support Condition for $\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$ (Appendix C.2, line 1212)

- **Source location and statement (`XTable_mathModel.tex`, lines 1208–1213)**:
  At the end of the proof of Theorem 3.6, the text justifies simplifying the outer
  sum over $\mathcal{S}' \subseteq \mathcal{J}_\cup$ by writing *"using that
  $|\mathcal{B}| + |\mathcal{B}'| = |\mathcal{B}_\cup| + |\mathcal{B}_\cap| = 2|\mathcal{B}_\cup| - |\mathcal{B}_\Delta|$,
  that $\mathcal{B}_\cup \setminus \mathcal{J}_\cap \subseteq \mathcal{B}_\Delta$, and that
  $\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$."*
- **Note**:
  1. For fixed $\mathcal{J}, \mathcal{J}'$ and an arbitrary summation index $\mathcal{S}' \subseteq \mathcal{J}_\cup$,
     the set equality $\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$
     does not hold unconditionally: it holds if and only if $\mathcal{J}_\Delta = \mathcal{J}_\cup \setminus \mathcal{J}_\cap \subseteq \mathcal{S}'$.
     When $\mathcal{B} \subseteq \mathcal{J}$ and $\mathcal{B}' \subseteq \mathcal{J}'$, the
     inner sum constraint is $\mathcal{B}_\Delta \subseteq \mathcal{S}'$ (not
     $\mathcal{J}_\Delta \subseteq \mathcal{S}'$), and the cardinality relation needed in lines
     1168–1206 holds via the binomial cancellation over $\mathcal{B}, \mathcal{B}'$ without
     requiring $\mathcal{J}_\Delta \subseteq \mathcal{S}'$.
  2. Note that $\mathcal{B}_\cup \setminus \mathcal{J}_\cap \subseteq \mathcal{B}_\Delta$
     does hold whenever $\mathcal{B} \subseteq \mathcal{J}$ and $\mathcal{B}' \subseteq \mathcal{J}'$
     (since $\mathcal{B} \cap \mathcal{B}' \subseteq \mathcal{J}_\cap$), so it is specifically
     the assertion $\mathcal{J}_\cup \setminus \mathcal{S}' = \mathcal{J}_\cap \setminus \mathcal{S}'$
     at line 1212 that omits the hypothesis $\mathcal{J}_\Delta \subseteq \mathcal{S}'$.
- **Compiling counterexample**:
  [`erratum_appendix_t_var_set_diff_witness`](Papers/arxiv_2205_11121/Errata.lean) exhibits distinct subsets
  `J = {0}`, `J' = {1}` in `Fin 2` and `S' = ∅ ⊆ J ∪ J'`, proving
  `S' ⊆ J ∪ J' ∧ (J ∪ J') \ S' ≠ (J ∩ J') \ S'` (`{0, 1} ≠ ∅`).
- **Amended formalization**:
  [`erratum_appendix_t_var_set_diff_iff`](Papers/arxiv_2205_11121/Errata.lean) proves the exact characterization
  `(J ∪ J') \ S' = (J ∩ J') \ S' ↔ (J ∪ J') \ (J ∩ J') ⊆ S'`, and
  [`tmdhCovSandwich_eq_tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean) proves the target identity of Theorem 3.6
  directly via product-sum factorization over `↥(J ∪ J') → Bool × Bool` without
  assuming $\mathcal{J}_\Delta \subseteq \mathcal{S}'$.

## Source & Attribution

- **Title**: *A normal approximation for joint frequency estimatation under Local Differential Privacy*
- **Author(s)**: Thomas Carette
- **Copyright**: Copyright © 2022 Thomas Carette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11121 (`arXiv:2205.11121v2`); arXiv cs.CR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2205.11121v2` (`XTable_mathModel.tex`, compiled lines 1–1222 stopping at `\end{document}`; post-`\end{document}` lines 1225–1313 are excluded).
- **Compiled TeX coverage**: Every formalizable compiled definition, lemma, proposition, and theorem in Sections 2–4 and Appendices A–C is proved without `sorry` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with compiling counterexamples and amended statements for five intermediate/section statement discrepancies documented in `## Formalization Notes`.
- **Out-of-scope heuristic and empirical discussion**: Sections 3 and 4 invoke the multivariate Central Limit Theorem heuristically (Eqs. (20)–(21)) and display Monte Carlo simulation plots (Figures 1–3 in `figures/*.png`). No quantitative CLT / Berry–Esseen limit theorem is stated or proved in the paper or formalized here; all finite-sample PMDH/TMDH normal-parameter formulas, matrix-inversion theorems, hypergeometric exact conditional laws/moments, and 3D Gaussian Schur-complement conditional formulas are proved in full.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2205_11121.lean`](Papers/arxiv_2205_11121/).

| Source section & label | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 2.1 (Definitions 2.1–2.2) | Discrete and measure-theoretic $(\varepsilon,\delta)$-DP, $(\varepsilon,\delta)$-LDP, pure $\varepsilon$-LDP, and product-dataset bridge | [`IsLocalDP`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`IsPureLocalDP`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`IsMeasureLocalDP`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`piKernel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`IsLocalDP.isApproxDP_piKernel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean) |
| Section 2.2 (Eqs. (1)–(2), lines 171–189) | Binary randomized response $\mathbf{R}_{p,q}$, composition monoid on $[0,1]^2$, open-simplex closure, exact commutativity criterion, and sharp pure LDP bound | [`randomizedResponseKernel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`compKernel_randomizedResponseKernel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`randomizedResponseKernel_Ioo_closed`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`compKernel_randomizedResponseKernel_comm_iff`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`isPureLocalDP_randomizedResponseKernel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/Defs.lean), [`erratum_rr_open_interior_no_identity`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`erratum_rr_comm_non_symmetric_witness`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) |
| Section 2.3 (Definition 2.3, Eqs. (8)–(9)) | Wang–Blocki–Li–Jha pure LDP protocols, Bernoulli support-indicator laws, unbiased frequency estimators, and exact variances (RR, Direct Encoding, SUE/OUE) | [`BasisPureLDPProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`PureLDPProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`BasisPureLDPProtocol.hasLaw_supportIndicator`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`BasisPureLDPProtocol.integral_freqEstimator`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`BasisPureLDPProtocol.variance_freqEstimator`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`unaryEncodingProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`sueProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`oueProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean) |
| Section 2.4 (Eqs. (16)–(18)) | Multi-feature product pure LDP protocols, disjoint-union feature basis, evidence matrix pushforward to `pmdhMeasure`, and additive privacy composition | [`productPureLDPProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`indepFun_freqEstimator_productPureLDPProtocol`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/LocalDifferentialPrivacy/PureProtocols.lean), [`productUnaryEncoding`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`recordFeatureSet`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`evidenceMatrix`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`map_evidenceMatrix_productUnaryEncoding_eq_pmdhMeasure`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`productUnaryEncoding_isPureLocalDP_and_isPureDP`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) |
| Section 3.1.1 (Theorem 3.1, Eqs. (23)–(27)) | Expected PMDH co-occurrence formula, block-triangular matrix equation $\hat{\mu} = M T + N P$, and Sherman–Morrison rank-one constraint update | [`pmdh_exp_coocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdhMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdhBaselineVec`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdh_exp_vec_eq`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`sherman_morrison_inv`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdhMatrix_sherman_morrison`](Papers/arxiv_2205_11121/MatrixInversion.lean) |
| Section 3.1.2 (Theorems 3.2–3.3, lines 377–381) | Variance and covariance of PMDH co-occurrence counts, disjoint-subset vanishing, and low-order specializations $V(c_i, c_{ij})$ and $V(c_{ij}, c_{jk})$ | [`pmdh_var_coocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdh_cov_coocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdh_cov_coocc_of_disjoint`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdhCov_singleton_pair`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdhCov_pair_pair_overlap`](Papers/arxiv_2205_11121/SBSAndPMDH.lean) |
| Section 3.2 (Lemma 3.4) | Closed-form block inverse $M^{-1}$ of the PMDH expectation matrix via ordered Stirling numbers and nilpotent Neumann series | [`pmdhInvMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdhInvMatrix_mul_pmdhMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdhMatrix_mul_pmdhInvMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`inv_pmdhMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdh_inv_mulVec_exp`](Papers/arxiv_2205_11121/MatrixInversion.lean) |
| Section 3.2.1 (Theorem 3.5) | Closed-form TMDH mean estimator $\mu_{\mathcal{I}}(C)$, matrix-vector equivalence, and unbiasedness under `pmdhMeasure` | [`tmdhMean`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhMean_singleton`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`pmdhInvMatrix_mulVec_sub_eq_tmdhMean`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhEstimator`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`pmdh_integral_tmdhEstimator`](Papers/arxiv_2205_11121/TMDHEstimators.lean) |
| Section 3.2.2 (Theorem 3.6, Eq. (39), lines 452–460) | Plug-in sandwich identity $M^{-1} \hat{\Sigma}(c) (M^{-1})^T$, closed-form TMDH covariance theorem, sampling covariance unbiasedness, and low-order variance/covariance formulas | [`pmdhPlugInCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCovSandwich`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCovSandwich_eq_matrix_mul`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCovSandwich_eq_tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`pmdh_cov_tmdhEstimator_eq_integral_tmdhCov`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhVar_singleton`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhVar_pair`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCov_pair_singleton`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`tmdhCov_pair_pair_overlap`](Papers/arxiv_2205_11121/TMDHEstimators.lean) |
| Section 4.1 (lines 464–481) | Hypergeometric exact conditional law and moments, 3D SBS Gaussian covariance Schur complement, and 4-variable binary benchmark ($p = 1/10, q = 4/5$) | [`exact_cond_coocc_hasLaw_hypergeometric`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`exact_cond_coocc_mean`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`exact_cond_coocc_variance`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`sbs_cond_coocc_hasLaw_hypergeometric`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`pmdhPairApproxMean`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`pmdhPairApproxCov`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`posDef_pmdhPairApproxCov`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`gaussian_cond_coocc_mean`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`gaussian_cond_coocc_variance`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`benchmark_four_binary_vars_valid`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean) |
| Appendix A (Definition A.1, Lemma A.1) | Synchronous Bernoulli Sequences (SBS), slice row-type counts, and Möbius inversion between `rowTypeCount` and `trueCoocc` | [`sbsMeasure`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`cooccCount`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`trueCoocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`rowTypeCount`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`trueCoocc_eq_sum_rowTypeCount`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`rowTypeCount_eq_sum_trueCoocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean) |
| Appendix B.1–B.4 (Lemmas B.1–B.2) | Binomial-convolution marginal law of `cooccCountNat`, multinomial law of SBS row types, SBS co-occurrence covariance formula, and PMDH expectation/covariance proofs | [`pmdhBinomialCount`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdhBinomialCount_int_eq_sum_trueCoocc`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`pmdh_cooccCountNat_hasLaw`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`hasLaw_rowTypeCountSBS`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`sbs_rowType_covariance`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`sbs_coocc_covariance`](Papers/arxiv_2205_11121/SBSAndPMDH.lean), [`erratum_sbs_cov_product_identity_witness`](Papers/arxiv_2205_11121/Errata.lean) |
| Appendix B.5 & C.1 (Lemma C.1) | Subset incidence block multiplication $\mathbb{K}^{(\alpha\beta)}\mathbb{K}^{(\beta\gamma)}$, ordered Stirling recursion and alternating sum, nilpotent Neumann expansion, and 3-column check | [`kmBlock`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`kmBlock_mul_kmBlock`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`orderedStirling`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`altSum_orderedStirling`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`pmdhNeumannStep_pow_eq`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`fin3_kmBlock_32_mul_21`](Papers/arxiv_2205_11121/MatrixInversion.lean), [`fin3_pmdhMatrix_mul_pmdhInvMatrix`](Papers/arxiv_2205_11121/MatrixInversion.lean) |
| Appendix C.2 (lines 1096–1213) | Algebraic proof of TMDH mean and covariance formulas, intermediate inner-sum sign check, and set-difference support condition | [`pmdhPlugInCov_eq_sum_symmDiff`](Papers/arxiv_2205_11121/TMDHEstimators.lean), [`appendix_t_var_inner_sum_eq`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`erratum_appendix_t_var_sign_ne_witness`](Papers/arxiv_2205_11121/ProtocolBridgeAndValidation.lean), [`erratum_appendix_t_var_set_diff_iff`](Papers/arxiv_2205_11121/Errata.lean), [`erratum_appendix_t_var_set_diff_witness`](Papers/arxiv_2205_11121/Errata.lean) |
