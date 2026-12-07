# Formalization of *Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Umberto Martínez-Peñas,
*Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`), verified entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in
`main.tex` are formalized on canonical shared carriers
(`TauCeti.LinearCode`, `Matrix.generatedBy`, `Submodule.euclideanDual`, `TauCeti.IsMDS`,
`hammingNorm`, `RankMetric.rankWeight`, `RankMetric.QPoly`, `FiniteField.frobeniusAlgHom`). A minor
missing invertibility hypothesis (`a d - b c ≠ 0`) in the equivalence of Proposition 10
(`main.tex:431-442`) is documented in [Formalization Notes](#formalization-notes) together with a formally verified
counterexample over $\mathbb{F}_2 \subset \mathbb{F}_8$, the sharp repaired equivalence, and the
unconditional proof of the second claim of Proposition 10.

## Formalization Notes

This section records verified discrepancies in the compiled source of Umberto Martínez-Peñas,
*Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`, `main.tex`).

### 1. Proposition 10 (Section 6, `main.tex:431-442`) — Missing invertibility condition `a d - b c ≠ 0`

- **Location**: `main.tex:431-442` (proof at `main.tex:443-455`), `arXiv:2212.05528v1`.
- **Statement in source**: Assuming $(0, 0) \notin \{(a, c), (b, d), (a, b), (c, d)\}$, Proposition 10 asserts that the $2$-dimensional rank-extended code $\mathcal{C}_e$ with generator matrix $G_e$ is MSRD for $d_e = d_{SR} + d_R$ if and only if
  $$
  -\tau^{-1} \notin \bigcup_{i=1}^{q-1} \left\{ a_i \beta^{q-1} \,\middle|\, \beta \in \bigcup_{j=1}^\mu \mathcal{H}_j \setminus \{0\} \right\}
  $$
  for every $\tau \in \mathbb{F}_{q^m}^*$ such that $a + \tau b$ and $c + \tau d$ are $\mathbb{F}_q$-linearly dependent.
- **Note**: In the proof (`main.tex:448`), the author implicitly assumes that whenever $a + \tau b$ and $c + \tau d$ are $\mathbb{F}_q$-linearly dependent, the rank weight $\mathrm{wt}_R(a + \tau b, c + \tau d)$ equals $1$. However, if the $2 \times 2$ extension block $\begin{pmatrix} a & c \\ b & d \end{pmatrix}$ is singular ($ad - bc = 0$), there exists $\tau \in \mathbb{F}_{q^m}^*$ with $(a + \tau b, c + \tau d) = (0, 0)$, giving $\mathrm{wt}_R(a + \tau b, c + \tau d) = 0$. For this $\tau$, the nonzero codeword $(\mathbf{g}_1 + \tau \mathbf{g}_2, 0, 0) \in \mathcal{C}_e$ has extended weight $\mathrm{wt}_{SR}(\mathbf{g}_1 + \tau \mathbf{g}_2) \le n < n + 1$, so $\mathcal{C}_e$ is never MSRD even when $-\tau^{-1}$ avoids the set above.
- **Formalized counterexample**: `Papers.arxiv_2212_05528.counterexample_literal_prop3` (in `Papers/arxiv_2212_05528/NegativeResult.lean`), proved under standard Lean axioms. Over $\mathbb{F}_2 \subset \mathbb{F}_8 = \mathbb{F}_2[\alpha]/(\alpha^3 + \alpha + 1)$ with $\ell = 1$, $a_1 = 1$, $\mu = 1$, $r = 2$, $\boldsymbol\beta = (1, \alpha)$, and $(a, b, c, d) = (\alpha^2, 1, \alpha^3, \alpha)$:
  - all hypotheses of Proposition 10 hold, including $(0, 0) \notin \{(a, c), (b, d), (a, b), (c, d)\}$;
  - the unique $\tau \in \mathbb{F}_8^*$ making $a + \tau b = \alpha^2 + \tau$ and $c + \tau d = \alpha(\alpha^2 + \tau)$ linearly dependent over $\mathbb{F}_2$ is $\tau = \alpha^2$;
  - $-\tau^{-1} = \alpha^5 = \alpha^2 + \alpha + 1 \notin \{1, \alpha, 1 + \alpha\} = \{a_1 \beta \mid \beta \in \mathcal{H}_1 \setminus \{0\}\}$;
  - yet $\mathcal{C}_e$ is not MSRD for $d_e$ (since $a d - b c = 0$ and $\mathrm{row}_0 + \alpha^2 \mathrm{row}_1$ has extended weight $\le 2 < 3$).
- **Adjusted formulation and downstream status**: Adding the invertibility condition $a d - b c \neq 0$ (which also implies $(0, 0) \notin \{(a, c), (b, d), (a, b), (c, d)\}$) repairs the equivalence completely (`Papers.arxiv_2212_05528.isRankExtendedMSRD_rankDoublyExtendedCode_iff_of_det_ne_zero`), and the full characterization for arbitrary $a, b, c, d \in \mathbb{F}_{q^m}$ holds with `a₀ * d₀ - b₀ * c₀ ≠ 0` conjoined on the right-hand side (`Papers.arxiv_2212_05528.isRankExtendedMSRD_rankDoublyExtendedCode_iff`). The second assertion of Proposition 10 — that $\mathcal{C}_e$ is not MSRD for any $a, b, c, d \in \mathbb{F}_{q^m}$ whenever $\bigcup_{j=1}^\mu \mathcal{H}_j = \mathbb{F}_{q^m}$ — holds unconditionally without modification (`Papers.arxiv_2212_05528.not_isRankExtendedMSRD_rankDoublyExtendedCode_of_iUnion_eq_univ`).

### 2. Theorem 2 & Corollary 7 (Section 4, `main.tex:251, 256-269, 325-329`) — Explicit full-rank condition

- **Location**: `main.tex:251` (Definition 4), `main.tex:256-269` (Theorem 2), and `main.tex:325-329` (Corollary 7), `arXiv:2212.05528v1`.
- **Convention**: Definition 4 defines $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ as "the $k$-dimensional linear code generated by $M_k(\mathbf{a}, \boldsymbol\beta)$". Because the row span `extendedMooreCode K L k a β` is defined unconditionally and can have dimension strictly less than $k$ for degenerate $\boldsymbol\beta$, `isBlockMSRD_extendedMooreCode_iff` (Theorem 2) and `isBlockExtendedMSRD_doublyExtendedMooreCode_iff` (Corollary 7) explicitly state the full-rank conjunct `Module.finrank L (extendedMooreCode K L k a β) = k` on the $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ side (on the doubly extended side, `IsBlockExtendedMSRD` automatically implies full rank $k$).

## Source & Attribution

- **Title**: *Doubly and triply extended MSRD codes*
- **Author(s)**: Umberto Martínez-Peñas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.05528 (`arXiv:2212.05528v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2212_05528/Defs.lean` | Section 2 weights, associated metrics, minimum distance, general & linear Singleton bounds, $\ell$-ary sums of metrics, and canonical Section 4–7 carriers (sum-rank weight, extended/shifted Moore matrices, doubly/triply extended codes, rank-extended sum-rank weight, one-weight codes). |
| `Papers/arxiv_2212_05528/MultiplyExtended.lean` | Section 3: Theorem 1, Corollary 1, Remark 2 (systematic MDS square-submatrix criterion), the subcode inclusion lattice, and Proposition 3 (dual lattice). |
| `Papers/arxiv_2212_05528/ExtendedMoore.lean` | Section 4 foundations: finite-field norm & Hilbert's Theorem 90 lemmas, twisted Ore polynomial root bound, Definition 4 (extended Moore matrices), Theorem 2 (MSRD characterization of extended Moore codes), the $(\mathcal{C}_k, \mathcal{C}_{k-1}, \mathcal{D}_{k-1}, \mathcal{D}_{k-2})$ lattice, and Lemma 5. |
| `Papers/arxiv_2212_05528/DoublyAndTriplyExtended.lean` | Section 4 Definition 6 and Corollary 7 (+ linearized Reed–Solomon specialization) and Section 5: Theorem 3, Proposition 8, and Remark 9. |
| `Papers/arxiv_2212_05528/NegativeResult.lean` | Section 6: Proposition 10 counterexample (see [Formalization Notes](#formalization-notes)), sharp amended Proposition 10, unconditional impossibility when $\bigcup_j \mathcal{H}_j = \mathbb{F}_{q^m}$, and Lemma 11 (field-reduction union criterion). |
| `Papers/arxiv_2212_05528/OneWeight.lean` | Section 7: Proposition 12, field-reduction and linearized Reed–Solomon one-weight corollaries, and Proposition 13. |

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2212_05528`) |
|---|---|
| §2 Weight, metric, min distance (`L103-116`) | `IsWeightFn`, `weightDist`, `codeMinDist`, `minWeight`, `codeMinDist_eq_minWeight` |
| §2 Singleton bound & sums (`L118-128`) | `SatisfiesSingletonBound`, `SatisfiesLinearSingletonBound`, `AttainsSingletonBound`, `satisfiesSingletonBound_of_le_hammingNorm`, `isWeightFn_sumWeight`, `satisfiesSingletonBound_sumWeight`, `satisfiesSingletonBound_sumTwoWeights`, `satisfiesSingletonBound_extWeight` |
| Theorem 1 (multiply extended minimum distance, `L142-176`) | `minWeight_multiplyExtendedCodeEmb`, `minWeight_multiplyExtendedCode`, `subcodeDist_multiplyExtendedCodeEmb`, `subcodeDist_multiplyExtendedCode` |
| Corollary 1 (multiply extended Singleton bound, `L180-195`) | `attainsSingletonBound_multiplyExtendedCodeEmb_iff`, `attainsSingletonBound_multiplyExtendedCode_iff`, `attainsSingletonBound_multiplyExtendedCode_iff_ne_bot` |
| Remark 2 (systematic MDS square-submatrix criterion, `L197-199`) | `isMDS_multiplyExtendedCode_self_iff`, `isMDS_multiplyExtendedCode_self_iff_submatrix_det_ne_zero` |
| §3 Subcode inclusion lattice (`L201-208`) | `subcodeI_sup`, `subcodeI_inf`, `subcodeI_le_iff`, `subcodeI_injective`, `isCodeLatticeEmbedding_subcodeI` |
| Proposition 3 (dual code lattice isomorphism, `L215-222`) | `dualCodeFamily`, `isCodeLatticeEmbedding_dualCodeFamily`, `isCodeLatticeEmbedding_dualCodeFamily_iff` |
| Definition 4 (extended Moore matrices, `L240-252`) | `fieldNorm`, `qGeomSum`, `extendedMooreMatrix`, `extendedMooreCode` |
| Theorem 2 (MSRD characterization of extended Moore codes, `L256-269`) | `blockSubspace`, `MooreMSRDConditions`, `isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions`, `isBlockMSRD_extendedMooreCode_iff` |
| §4 Shifted Moore codes & inclusion lattice (`L273-289`) | `shiftedMooreMatrix`, `shiftedMooreCode`, `extendedMooreCode_sup_shiftedMooreCode`, `extendedMooreCode_inf_shiftedMooreCode` |
| Lemma 5 (MSRD equivalence for shifted Moore codes, `L292-305`) | `semilinearShiftEquiv`, `blockSumRankWeight_semilinearShiftEquiv`, `isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode` |
| Definition 6 (doubly extended Moore matrices, `L309-321`) | `doublyExtendedMooreMatrix`, `doublyExtendedMooreCode` |
| Corollary 7 (doubly extended MSRD codes, `L325-333`) | `isBlockExtendedMSRD_doublyExtendedMooreCode_iff`, `isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions`, `isBlockExtendedMSRD_doublyExtendedMooreCode_lrs` |
| Theorem 3 (triply extended MSRD codes for even $q$ and odd $m$, `L344-367`) | `triplyExtendedMooreMatrix`, `triplyExtendedMooreCode`, `isBlockExtendedMSRD_triplyExtendedMooreCode` |
| Proposition 8 (triply extended LRS codes not MSRD for even $m$ or odd $q$, `L371-408`) | `not_isBlockExtendedMSRD_triplyExtendedMooreCode_lrs` |
| Remark 9 (generalized triply extended non-MSRD cases, `L410-412`) | `not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_even_finrank`, `not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_odd_card_odd_finrank`, `not_isBlockExtendedMSRD_triplyExtendedMooreCode_general` |
| Proposition 10 (rank-metric doubly extended codes, `L431-455`) | `counterexample_literal_prop3` (see [Formalization Notes](#formalization-notes)), `isRankExtendedMSRD_rankDoublyExtendedCode_iff`, `isRankExtendedMSRD_rankDoublyExtendedCode_iff_of_det_ne_zero`, `not_isRankExtendedMSRD_rankDoublyExtendedCode_of_iUnion_eq_univ` |
| Lemma 11 (union condition for field reduction, `L471-476`) | `iUnion_blockSubspace_eq_univ_iff_fieldReduction` |
| Proposition 12 (one-weight characterization for doubly extended codes, `L488-507`) | `isOneWeightCode_doublyExtendedMooreCode_two_iff` |
| §7 Field-reduction & LRS one-weight corollaries (`L486, L509-511`) | `isOneWeightCode_doublyExtendedMooreCode_two_fieldReduction_iff`, `isOneWeightCode_doublyExtendedMooreCode_two_lrs` |
| Proposition 13 (triply extended MSRD codes are not one-weight for $q = 2$, `L515-534`) | `triplyExtendedMooreCode_isBlockExtendedMSRD_and_not_oneWeight` |
