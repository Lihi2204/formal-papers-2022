# On DNA Codes Over the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of:

- **Authors**: Shibsankar Das, Krishna Gopal Benerjee, Adrish Banerjee
- **Title**: *On DNA Codes Over the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$*
- **arXiv**: `arXiv:2211.13925v1` (https://arxiv.org/abs/2211.13925)

## Formalization Notes

The notes below record two minor algebraic discrepancies encountered when formalizing `arXiv:2211.13925v1` (*"On DNA Codes Over the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$"* by Shibsankar Das, Krishna Gopal Benerjee, and Adrish Banerjee).

### 1. Section III-B, Property 2 (, `ITW_2022.tex` lines 285–287)

- **Source location**: `ITW_2022.tex`, lines 285–287, used in the proof of Theorem 2 (, lines 329–333) in `arXiv:2211.13925v1`.
- **Source statement**: For two length-$n$ vectors $\mathbf{x}, \mathbf{y} \in R^n$,
  $$\psi^{-1}\left(\psi(a\mathbf{x} + b\mathbf{y})^r\right) = a\psi^{-1}\left(\psi(\mathbf{x})^r\right) + b\psi^{-1}\left(\psi(\mathbf{y})^r\right).$$
- **Explanation**: In Section III-A (lines 195–197 and 203), the map $\psi : R \to \Sigma_{\mathrm{DNA}}^3$ satisfies $\psi(x)^r = \psi(x^r)$ where $x^r = c + bu + au^2$ for $x = a + bu + cu^2 \in R$, and for $\mathbf{x} = (x_1, \ldots, x_n) \in R^n$,
  $$\psi^{-1}(\psi(\mathbf{x})^r) = (x_n^r, x_{n-1}^r, \ldots, x_1^r).$$
  Because $x^r = u^2 \bar{x}$, where $\bar{x} = a + cu + bu^2$ is the ring automorphism of $R = \mathbb{Z}_4[u]/\langle u^3 - 1\rangle$ interchanging $u$ and $u^2$, scalar multiplication under element reversal satisfies
  $$(a \cdot x)^r = \bar{a} \cdot x^r$$
  for all $a, x \in R$ (`Papers.arxiv_2211_13925.RingR.rev_mul`). Consequently, $(a \cdot x)^r = a \cdot x^r$ holds for all $x \in R$ if and only if $\bar{a} = a$ (i.e., $a_1 = a_2$, which holds in particular for all $a \in \mathbb{Z}_4$; `Papers.arxiv_2211_13925.RingR.forall_rev_mul_eq_iff`). When $a = u \in R$, $b = 0$, $n = 1$, and $\mathbf{x} = (1)$, we have $1^r = u^2$ and $u^r = u$, so $\psi^{-1}(\psi(a\mathbf{x})^r) = (u^r) = (u)$, whereas $a\psi^{-1}(\psi(\mathbf{x})^r) = (u \cdot 1^r) = (u \cdot u^2) = (1) \neq (u)$.
- **Formal counterexamples**: `Papers.arxiv_2211_13925.property2_counterexample` and `Papers.arxiv_2211_13925.not_property2_linear` in `Papers/arxiv_2211_13925/GauMap.lean`.
- **Amended statements**:
  1. `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb`: for all $a, b \in R$ and $\mathbf{x}, \mathbf{y} \in R^n$,
     $$\psi^{-1}\left(\psi(a\mathbf{x} + b\mathbf{y})^r\right) = \bar{a}\psi^{-1}\left(\psi(\mathbf{x})^r\right) + \bar{b}\psi^{-1}\left(\psi(\mathbf{y})^r\right).$$
  2. `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb_of_conj_eq` and `Papers.arxiv_2211_13925.vecPsi_symm_dnaRev_linear_comb_ofZMod`: for all $a, b \in R$ satisfying $\bar{a} = a$ and $\bar{b} = b$ (in particular all $a, b \in \mathbb{Z}_4$) and all $\mathbf{x}, \mathbf{y} \in R^n$,
     $$\psi^{-1}\left(\psi(a\mathbf{x} + b\mathbf{y})^r\right) = a\psi^{-1}\left(\psi(\mathbf{x})^r\right) + b\psi^{-1}\left(\psi(\mathbf{y})^r\right).$$
  3. **Impact on downstream results**: None. Because $\bar{a}_i \in R$ for every $a_i \in R$ and $\langle \mathcal{G} \rangle$ is an $R$-submodule closed under multiplication by arbitrary scalars in $R$, Theorem 2 (, `Papers.arxiv_2211_13925.dnaRev_mem_image_rowCode`) and all subsequent results in the paper hold unconditionally as stated.

### 2. Section IV, Remark 2 (, `ITW_2022.tex` line 433)

- **Source location**: `ITW_2022.tex`, lines 431–435 in `arXiv:2211.13925v1`.
- **Source statement**: For any positive integer $m$ and $z \in \mathcal{Z} \setminus E$, where $\mathcal{Z}$ is the collection of all zero divisors of $R$ and $E = \{2u+2u^2, 2+2u^2, 2+2u, 1+u+2u^2, 1+2u+u^2, 2+u+u^2, 2+3u+3u^2, 3+2u+3u^2, 3+3u+2u^2, u+3u^2, 3u+u^2, 1+3u^2, 1+3u, 3+u^2, 3+u\}$, we have $2 + 2u + 2u^2 \in \langle z \rangle$ and thus ${\bf 2 + 2u + 2u^2} \in \langle \mathcal{G}_{1,m}(z) \rangle$.
- **Explanation**: In Section II (line 100), $\mathcal{Z}$ denotes the full $40$-element set of zero divisors (non-units) of $R$, which contains $0$ (`(0 : RingR) ∈ RingR.zeroDivisorFinset`). Because $0 \notin E$, the stated set difference $\mathcal{Z} \setminus E$ includes $z = 0$; however, $\langle 0 \rangle = \{0\}$, so $2 + 2u + 2u^2 \notin \langle 0 \rangle$ and ${\bf 2 + 2u + 2u^2} \notin \mathcal{R}(1, m; 0)$ for every $m \in \mathbb{N}$.
- **Formal counterexample**: `Papers.arxiv_2211_13925.remark2_zero_counterexample` in `Papers/arxiv_2211_13925/ReedMullerDNA.lean`.
- **Amended statements**:
  1. `Papers.arxiv_2211_13925.twoAll_mem_span_iff_notMem_excluded` and `Papers.arxiv_2211_13925.twoAll_mem_span_of_mem_zeroDivisorFinset_sdiff`: for every nonzero $z \in \mathcal{Z} \setminus (\{0\} \cup E)$ (and in fact every nonzero $z \in R \setminus E$), $2 + 2u + 2u^2 \in \langle z \rangle$.
  2. `Papers.arxiv_2211_13925.twoAllVec_mem_rmCode` and `Papers.arxiv_2211_13925.twoAllVec_mem_rmCode_of_mem_zeroDivisorFinset_sdiff`: for every $z \in \mathcal{Z} \setminus (\{0\} \cup E)$ and every $m \in \mathbb{N}$, ${\bf 2 + 2u + 2u^2} \in \mathcal{R}(1, m; z)$.
  3. **Impact on downstream results**: None. Downstream Theorems 5–8 and Examples 1–2 apply only to units $z \in \mathcal{U}$ and to $z \in \{2, 2u, 2u^2\}$, all of which are nonzero and outside $E$.

## Source & Attribution

- **Title**: *On DNA Codes Over the Non-Chain Ring $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$*
- **Author(s)**: Shibsankar Das, Krishna Gopal Benerjee, Adrish Banerjee
- **Copyright**: Copyright © 2022 Shibsankar Das, Krishna Gopal Benerjee, Adrish Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13925 (`arXiv:2211.13925v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, properties, lemmas, theorems, corollaries, remarks, and worked examples from Sections II–V of `arXiv:2211.13925v1` are formalized inside `namespace Papers.arxiv_2211_13925` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (reusing `PaperLib/InformationTheory/Coding/DNACode/Basic.lean`, `PaperLib/RingTheory/LocalRing/ChainRing.lean`, and `TauCeti/InformationTheory/Coding/{Basic,MinimumDistance/Basic}.lean`), and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or unproved conjecture hypotheses.

Two minor algebraic discrepancies in `arXiv:2211.13925v1` are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`: (1) Property 2 (, `ITW_2022.tex:285–287`), where element reversal is semilinear (`(a * x).rev = a.conj * x.rev`); and (2) Remark 2 (, `ITW_2022.tex:433`), where $0 \in \mathcal{Z}$ must also be excluded alongside the 15 listed nonzero zero divisors. Neither affects Theorems 2, 3, 5–8 or Examples 1–2. In Section V (`ITW_2022.tex:533`), the prose refers to `\ref{eg:1}` where Example 2 (`\ref{eg:2}`, parameters $(12, 512, 2)$ and rate $0.375$) is intended.

## Module Mapping

| Paper Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable DNA coding carriers & constraints | `PaperLib/InformationTheory/Coding/DNACode/Basic.lean` | `InformationTheory.Coding.Nucleotide`, `vecRev`, `DNAWord`, `dnaRev`, `dnaCompl`, `dnaRevCompl`, `gcContent`, `HasHomopolymerRun`, `HomopolymerFreeAbove`, `SatisfiesHomopolymerConstraint`, `SatisfiesGCContentConstraint`, `SatisfiesReversibleConstraint`, `SatisfiesRevComplConstraint`, `relativeMinHammingDist`, `dnaCodeRate` |
| Section II setup: Ring $R$ & row codes | `Papers/arxiv_2211_13925/Defs.lean` | `RingR`, `RingR.u`, `RingR.u_cube`, `RingR.ofZMod`, `RingR.rev`, `RingR.conj`, `RingR.twoAll`, `rowCode` |
| Section II: Preliminaries — Ring $R$ and DNA Sequences | `Papers/arxiv_2211_13925/RingAndDNA.lean` | `RingR.eq_decomp`, `RingR.existsUnique_decomp`, `RingR.equivMonoidAlgebra`, `RingR.card_eq`, `RingR.unitFinset`, `RingR.mem_unitFinset_iff_isUnit`, `RingR.card_unitFinset`, `RingR.zeroDivisorFinset`, `RingR.card_zeroDivisorFinset`, `RingR.incomparable_principal_ideals`, `RingR.not_isChain_ideals`, `RingR.not_isLocalRing`, `RingR.not_isFiniteChainRing`, `RingR.rev_mul`, `RingR.forall_rev_mul_eq_iff`, `RingR.exists_mul_eq_rev`, `mem_rowCode_iff`, `exampleCAAAGGT_homopolymer_run_three`, `exampleCAAAGGT_not_homopolymerRun_four`, `exampleCAAAGGT_gcContent` |
| Section III: Distance Conserving Map $\psi$, Gau Distance $d_{\mathrm{G}}$, and Ideal $\langle z \rangle$ | `Papers/arxiv_2211_13925/GauMap.lean` | `psi`, `psiEquiv`, `boxPos`, `boxPos_bijective`, `boxPos_example`, `gauDist`, `gauDistReal`, `gauMetricSpace`, `vecGauDist`, `vecGauMetricSpace`, `minGauDist`, `example_vecGauDist_four`, `psi_compl_eq` (Eq. 1), `psi_rev_eq` (Eq. 2), `vecPsi`, `vecPsiEquiv`, `hammingDist_vecPsi`, `isometry_psi`, `isometry_vecPsi`, `hammingMinDist_image_vecPsi` (Property 1), `property2_counterexample`, `not_property2_linear`, `vecPsi_symm_dnaRev_linear_comb`, `vecPsi_symm_dnaRev_linear_comb_of_conj_eq`, `vecPsi_symm_dnaRev_linear_comb_ofZMod` (Property 2), `dnaCompl_mem_image_rowCode` (Theorem 1), `dnaRev_mem_image_rowCode` (Theorem 2), `satisfiesRevComplConstraint_image_rowCode`, `satisfiesReversible_and_revCompl_image_rowCode` (Corollary 1), `linearCode_to_dnaCode`, `linearCode_to_dnaCode_of_eq` (Theorem 3), `twoGenSet`, `idealTwoFinset`, `case_I_nonconstant_gcContent`, `case_I_exists_homopolymerRun`, `case_II_subcase_I_twoAll_notMem`, `case_II_subcase_II_span_twoAll`, `card_span_twoAll`, `case_II_gcContent_and_homopolymerFree`, `homopolymerFreeAbove_vecPsi_of_mem_span` (Lemma 1), `gcContent_vecPsi_of_mem_span` (Lemma 2), `dnaCode_over_ideal_two_properties` (Theorem 4) |
| Section IV: Reed-Muller Type DNA Codes $\mathcal{R}(1, m)$ | `Papers/arxiv_2211_13925/ReedMullerDNA.lean` | `rmGenMatrix` (Eq. 3), `rmCode`, `rmDNACode`, `vecRev_rmGenMatrix_row_zero`, `vecRev_rmGenMatrix_row_pos`, `vecRev_rmGenMatrix_row_mem`, `dnaRevPullback_rmGenMatrix_row_mem` (Remark 1), `excludedZeroDivisors`, `twoAll_mem_span_iff_notMem_excluded`, `remark2_zero_counterexample`, `twoAll_mem_span_of_mem_zeroDivisorFinset_sdiff`, `twoAllVec_mem_rmCode`, `twoAllVec_mem_rmCode_of_mem_zeroDivisorFinset_sdiff` (Remark 2), `rmCodeEquiv`, `card_rmCode`, `unit_rmCode_params` (Theorem 5), `unit_rmDNACode_main` (Theorem 6), `example1_rmDNACode` (Example 1), `twoGen_rmCode_params` (Theorem 7), `twoGen_rmDNACode_main` (Theorem 8), `example2_rmDNACode` (Example 2) |
| Remark 3 & Section V: Code Rates and Positive-Rate Family | `Papers/arxiv_2211_13925/Discussion.lean` | `unit_rmDNACode_rate`, `twoGen_rmDNACode_rate`, `dnaCodeRate_unit_rmDNACode`, `dnaCodeRate_twoGen_rmDNACode`, `tendsto_unit_rmDNACode_rate_zero`, `tendsto_twoGen_rmDNACode_rate_zero`, `tendsto_dnaCodeRate_unit_rmDNACode_zero`, `tendsto_dnaCodeRate_twoGen_rmDNACode_zero`, `ringCodeRate`, `dnaCodeRate_vecPsi`, `not_tendsto_zero_dnaCodeRate_vecPsi_of`, `evenParityTwoGenMatrix`, `evenParityTwoGenDNACode`, `evenParityTwoGenDNACode_main`, `tendsto_evenParityTwoGenDNACode_rate`, `not_tendsto_zero_evenParityTwoGenDNACode_rate`, `exists_nonvanishing_all_constraints_dnaCode_family` |
