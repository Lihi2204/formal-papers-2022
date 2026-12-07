# Quantum Locally Testable Code with Constant Soundness

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, and Guanyu Zhu,
*Quantum Locally Testable Code with Constant Soundness* (`arXiv:2209.11405v3`;
*Quantum* 8, 1501, 2024), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Lemma 2.5 (`main.tex` lines 290–292, in `arXiv:2209.11405v3`)**:
   - **Compiled statement**: "A quantum CSS code $\mathrm{CSS}(H_X, H_Z)$ is a QLTC with soundness
     $\rho$ if $C_X = \ker(H_X), C_Z = \ker(H_Z)$ are CLTCs of soundness $\rho$. Conversely, if
     $\mathrm{CSS}(H_X, H_Z)$ is a QLTC with soundness $\rho$, then $C_X, C_Z$ are CLTCs of
     soundness at least $\rho / 2$."
   - **Clarification**: Under Definition 2.4 (`main.tex` lines 282–287), the quantum check operator
     $\frac{1}{m}\sum_{i=1}^m \frac{1}{2}(I - S_i)$ normalizes by the combined number of stabilizer
     generators $m = m_X + m_Z$, whereas Definition 2.3 normalizes $H_X$ by $m_X$ and $H_Z$ by
     $m_Z$. When $C_X$ and $C_Z$ have classical soundness $\rho$, averaging the $m_X$ $X$-checks
     and $m_Z$ $Z$-checks yields quantum operator soundness
     $\frac{\min(m_X, m_Z)}{m_X + m_Z}\rho$ (equal to $\rho / 2$ when $m_X = m_Z$), whereas the
     converse direction yields classical soundness $\frac{m_X + m_Z}{m_X}\rho \ge \rho$ for $H_X$
     and $\frac{m_X + m_Z}{m_Z}\rho \ge \rho$ for $H_Z$ (and in particular $\ge \rho / 2$). In
     Lemma 2.5 of `arXiv:2209.11405v3`, the factor of $1/2$ from Fact 17 of Eldar and Harrow is
     placed on the converse direction rather than the forward total-check average.
   - **Counterexamples and amended statements**:
     - `Papers.arxiv_2209_11405.errata_lemma_fact17_counterexample`
       (`Papers/arxiv_2209_11405/Preliminaries.lean`) and the positive-dimension `[[4, 2, 2]]`
       witness `Papers.arxiv_2209_11405.errata_lemma_fact17_dupCSSCode_counterexample`
       (`Papers/arxiv_2209_11405/CheckProduct.lean`) verify that for $H_0 = [1, 1]$ (classical
       soundness $2$) and $\bar{H}_0 = [H_0, H_0]$ (classical soundness $4$, logical dimension
       $2$, quantum distance $2$), the quantum operator soundness under Definition 2.4 is
       $\rho / 2$ ($1$ and $2$, respectively) and does not attain unhalved $\rho$ ($2$ and $4$).
     - Both componentwise CSS soundness (`CSSCode.HasSoundness`, preserving the paper's exact
       constants $\rho$, $2\rho$, and $4\rho$) and total-check operator soundness on the
       Definition 2.4 distance operator $D_Q$ (`CSSCode.HasOperatorSoundness`), together with the
       sharp forward and converse reductions `CSSCode.hasOperatorSoundness_of_hasSoundness`,
       `CSSCode.hasOperatorSoundness_half_of_hasSoundness`, and
       `CSSCode.hasSoundness_of_hasOperatorSoundness`, are formalized in
       `Papers/arxiv_2209_11405/Preliminaries.lean`.

2. **Claim 4.1 (`main.tex` lines 389–409) and
   Corollary 4.2 (`main.tex` lines 411–414, in `arXiv:2209.11405v3`)**:
   - **Compiled statement**: "The code $C$ with check matrix $H'\Pi^{-1}$ has soundness $\ge 1/r$,
     where $r$ is the rate of $C$."
   - **Clarification**: For an $m \times n$ systematic parity-check matrix $H' = [I_m \mid R]$ with
     $m$ linearly independent rows, the proof of Claim 4.1 (`main.tex` lines 397–407) establishes
     $d_{\mathrm{H}}(x, C) \le |H'x|$, so that
     $\frac{1}{m}|H'x| \ge \frac{n / m}{n} d_{\mathrm{H}}(x, C)$, and Appendix line 946 writes
     $n / m = 1 / r$. Because $C = \ker(H'\Pi^{-1})$ has dimension $k = n - m$ and rate
     $r = k / n = 1 - m / n$, the ratio $n / m$ is $\frac{1}{1 - r}$ rather than $\frac{1}{r}$
     (the two expressions coincide when $r = 1/2$, and $\frac{n}{m} \ge \frac{1}{r}$ holds whenever
     $r \ge 1/2$, i.e., $m \le k$). Downstream Lemma 4.3 (`main.tex` line 422) and
     Theorem 4.4 (`main.tex` line 503) state the factor $n_X / m_X$ directly.
   - **Counterexample and amended statements**:
     - `Papers.arxiv_2209_11405.errata_claim_tr_counterexample`
       (`Papers/arxiv_2209_11405/CheckProductLTC.lean`) constructs the systematic parity-check
       matrix $H' = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{bmatrix}$ of the classical
       $[3, 1, 3]$ binary repetition code $C = \{000, 111\} \le \mathbb{F}_2^3$ ($n = 3$, $m = 2$,
       $k = 1 > 0$, $d = 3 \ge 2$, rate $r = 1/3$): $H'$ has full row rank and satisfies classical
       soundness $n / m = \frac{1}{1 - r} = 3 / 2$, whereas soundness $1 / r = 3$ does not hold on
       $x = (1, 0, 0)$ (where $d_{\mathrm{H}}(x, C) = 1$ and $|H'x| / m = 1 / 2 < (3 / 3) \cdot 1$).
     - The sharp soundness bound $n / m = \frac{1}{1 - r} \ge 1$ and the conditional corollary
       giving soundness $\ge 1 / r$ whenever $m \le k$ ($r \ge 1/2$) are proved in
       `Papers/arxiv_2209_11405/CheckProductLTC.lean`.

3. **Theorem 1.3 (`main.tex` line 171)
   and Corollary 5.3 (`main.tex` line 625, in `arXiv:2209.11405v3`)**:
   - **Compiled statement**: Both summary statements write the number of physical qubits of the
     distance-balanced quantum code as $N = n\ell + m(\ell - 1)$.
   - **Clarification**: In Section 5.1–5.2 (`main.tex` lines 566 and 575), the base gauge-fixed CSS
     code $Q = \mathrm{CSS}([H, H], [I_n, I_n])$ has $2n$ physical qubits ($\mathbb{F}_2^{2n}$) and
     $m$ $X$-checks ($\mathbb{F}_2^m$). In the homological product chain complex $Q \times R$
     (Equation 6, `main.tex` lines 596–611), the physical qubit space is
     $C_1 = (\mathbb{F}_2^{2n} \otimes V) \oplus (\mathbb{F}_2^m \otimes E)$, which has dimension
     $N = 2n\ell + m(\ell - 1)$, matching Lemma 5.1 (`main.tex` line 614), Lemma 5.4
     (`main.tex` line 653), and Lemma 5.5 (`main.tex` lines 727 and 826).
   - **Counterexample and amended statements**:
     - `Papers.arxiv_2209_11405.errata_thm_newdistbala_qubit_count`
       (`Papers/arxiv_2209_11405/DistanceBalancing.lean`) verifies on any non-empty base code
       ($n \ge 1, \ell \ge 2$) that the physical qubit count of the constructed distance-balanced
       CSS code is $2n\ell + m(\ell - 1) \ne n\ell + m(\ell - 1)$.
     - Theorem 1.3 (`Papers/arxiv_2209_11405/DistanceBalancing.lean`) and Corollary 5.3
       (`Papers/arxiv_2209_11405/LineDistanceBalancing.lean`) are proved with the exact physical
       qubit count $N = 2n\ell + m(\ell - 1)$.

## Source & Attribution

- **Title**: *Quantum Locally Testable Code with Constant Soundness*
- **Author(s)**: Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, Guanyu Zhu
- **Copyright**: Copyright © 2022 Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, Guanyu Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11405 (`arXiv:2209.11405v3`); DOI: https://doi.org/10.22331/q-2024-10-18-1501; Quantum 8, 1501 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, fact, claim, lemma, corollary, and theorem of `arXiv:2209.11405v3`
(Sections 1–5 and Appendices A–B) is formalized in `namespace Papers.arxiv_2209_11405` under
standard Lean axioms with zero external axioms or `megatheorem`s:

1. **CSS Foundations (`Papers/arxiv_2209_11405/CSSDefs.lean`, Section 2)**:
   - Classical parity-check locality (`rowWeight`, `colWeight`, `HasRowWeightLe`,
     `HasColWeightLe`, `HasLocalityLe`), classical local testability (`HasSoundness`,
     `hasSoundness_iff_div`, `IsClassicalLTC`, `IsLDPCClassicalLTC`, Definition 2.3), and benchmark
     witnesses on the length-2 repetition parity-check matrix `rep2ParityCheck`.
   - Calderbank–Shor–Steane (CSS) quantum stabilizer codes (`CSSCode`, Definition 2.1),
     component codes and dual stabilizer spaces (`cX`, `cZ`, `cXDual`, `cZDual`), $n$-qubit
     state space (`QubitSpace`), multi-qubit Pauli operators (`pauliX`, `pauliZ`), normalized
     coset states (`cosetState`, Equation 1), coset-state spanning and Hilbert-space dimension
     (`CSSCode.codeSpace`, `CSSCode.codeSpace_eq_span_cosetState`, `CSSCode.finrank_codeSpace`),
     logical dimension (`CSSCode.logicalDim`), and CSS minimum distances (`cosetMinWeight`,
     `CSSCode.distX`, `CSSCode.distZ`, `CSSCode.minDist`, Fact 2.2).
2. **Fattening Distance Operator & QLTCs (`Papers/arxiv_2209_11405/Preliminaries.lean`, Section 2)**:
   - Tensor-product operators (`tensorOp`, `opSupportWeight`), $t$-fattening subspaces
     (`CSSCode.fattening`, `CSSCode.fattening_eq_span_pauli`), orthogonal projections (`orthProj`,
     `CSSCode.fatteningProj`), and the Definition 2.4 distance operator
     $D_Q = \sum_{t=1}^n t (\Pi_{Q_t} - \Pi_{Q_{t-1}})$ (`CSSCode.distOperator`,
     `CSSCode.distExpectation`).
   - Syndrome eigenspace decomposition (`CSSCode.projXSyndrome`, `CSSCode.projZSyndrome`,
     `CSSCode.syndromeProj`), Definition 2.4 operator soundness and QLTC predicates
     (`CSSCode.HasOperatorSoundness`, `CSSCode.hasOperatorSoundness_iff_div`,
     `CSSCode.hasOperatorSoundness_iff_cssDistExpectation`, `CSSCode.IsQLTC`, `CSSCode.IsLDPCQLTC`),
     componentwise soundness (`CSSCode.HasSoundness`), quantitative equivalence between quantum and
     classical soundness (`CSSCode.hasOperatorSoundness_of_hasSoundness`,
     `CSSCode.hasOperatorSoundness_half_of_hasSoundness`,
     `CSSCode.hasSoundness_of_hasOperatorSoundness`, Lemma 2.5), and the
     strict-separation witness `errataCounterexampleCSS_distExpectation_lt_cssDistExpectation`.
3. **Check Product of Codes (`Papers/arxiv_2209_11405/CheckProduct.lean`, Section 3 & Appendix A)**:
   - Motivating duplicated-check construction $\bar{H} = [H, H]$ (`dupParityCheck`, `dupCode`,
     Equation 3, Claim 3.1), duplicated CSS quantum code
     $\mathrm{CSS}(\bar{H}, \bar{H})$ (`dupCSSCode`), Corollary 3.2, and
     Lemma 1.1.
   - General classical check products $C_1 \star C_2 = \ker(H_1 \otimes H_2)$
     (`checkProductMatrix`, `checkProductCode`) and Lemma 3.3: dual tensor decomposition
     $C_1 \star C_2 = C_1 \otimes \mathbb{F}_2^{n_2} + \mathbb{F}_2^{n_1} \otimes C_2$,
     dimension formula $n_1 n_2 - (n_1 - k_1)(n_2 - k_2)$, and exact minimum distance
     $\min(d_1, d_2)$.
   - Check product of a quantum CSS code and a classical code
     $Q \star C = \mathrm{CSS}(H_X \otimes H, H_Z \otimes H)$ (`CSSCode.checkProduct`,
     Definition 3.4) and Lemma 3.5: exact quantum
     minimum distance $\min(d(C), d(C_X), d(C_Z))$.
4. **Random CSS Codes (`Papers/arxiv_2209_11405/RandomCSS.lean`, Section 4 Theorem 4.5 & Appendix B)**:
   - Stacked random parity-check matrices $W = \begin{bmatrix} N \\ M \end{bmatrix}$
     (`randomCheckN`, `randomCheckM`), classical code hierarchy $D = \ker(W) \le C = \ker(M)$
     and $C^\perp \le D^\perp = \mathrm{rowspace}(W)$ (`randomCodeC`, `randomSubcodeD`,
     `randomDualCodeD`), exact rate-$1/2$ dimension formulas for $n = 4m$, exact finite-sample
     uniform fiber counting and union bounds (`card_not_isGoodRandomCSSMatrix_le`,
     `prob_not_isGoodRandomCSSMatrix_le`), exponential failure decay, high-probability convergence
     to $1$ (`tendsto_randomCSSSuccessProb_one`, `IsGoodRandomCSSCode`, `randomCSSCodeProb`,
     `thm_dualcode_of_entropy`, `thm_dualcode`), and eventual existence of full-rank matrices $W$
     yielding rate-$1/2$ CSS codes where both $C$ and $D^\perp$ have linear minimum distance
     (`exists_isGoodRandomCSSMatrix`, `eventually_exists_isGoodRandomCSSMatrix`, Theorem 4.5).
5. **Check Product of a CLTC and a QLTC (`Papers/arxiv_2209_11405/CheckProductLTC.lean`,
   Section 4, Appendix B, & Theorem 1.2)**:
   - Systematic parity-check form $H' = [I_m \mid R]$ (Equation 4),
     Claim 4.1, and Corollary 4.2 (`cor_transform_classical`, `cor_transform_css`).
   - Lemma 4.3: local testability of $C_X \star C$ with
     soundness $\rho n_X / m_X$ and locality $w w_X$ when $H_X = [I_{m_X} \mid R]\Pi^{-1}$.
   - Theorem 4.4 (`thm_cp2QLTC_sys`, `thm_cp2QLTC`) exposing
     systematic parity-check witnesses (`sysParityCheckPerm RX eX`, `sysParityCheckPerm RZ eZ`)
     and exact information/check-set cardinalities (`|sX|`, `|sZ|`, `|sXᶜ|`, `|sZᶜ|`), and
     Theorem 1.2 (`thm_scale`, `thm_scale_asymptotic`): combining systematic
     check-product testability with rate-$1/2$ linear-distance random CSS codes to obtain QLTCs of
     componentwise soundness $4\rho$, Definition 2.4 operator soundness $2\rho$, parameters
     $[[n_1 n_2, (1 + r) n_1 n_2 / 2, \Theta(\min(d_1, n_2))]]$, and locality $O(n_2)$.
6. **Homological Product and Distance-Balancing Parameters
   (`Papers/arxiv_2209_11405/GaugeFixing.lean`, Section 5.2–5.3)**:
   - Star-graph (`starRepMatrix`, Equation 7) and line-graph (`lineRepMatrix`,
     Equation 5) repetition parity-check matrices of length $\ell = m + 1$.
   - Homological product chain complex $Q \times R$ (`homologicalProductCSS`,
     `starDistBalancedCSS`, `lineDistBalancedCSS`, Equation 6), exact
     dimension and distance identities, and $Z$-operator soundness bounds (Equation 8).
7. **Gauge Fixing, Star-Graph Distance Balancing, and Theorem 1.3
   (`Papers/arxiv_2209_11405/DistanceBalancing.lean`, Section 5.1 & 5.3)**:
   - Gauge-fixed duplicated CSS code $Q = \mathrm{CSS}([H, H], [I_n, I_n])$
     (`gaugeFixedCSSCode`, Section 5.1) with logical dimension $k$, $Z$-distance $d$,
     $X$-distance $2$, and soundness $2\rho$.
   - General star-graph hub fractions, two-sided $\Theta(\ell)$ hub weights, and constant average
     locality (`lem_newpara`, Lemma 5.4), $X$-operator soundness $1 / 3$ via Table 3,
     Lemma 5.5 (`lem_newsound`), Theorem 1.3 (`thm_newdistbala`), and the
     intended-domain witness `starDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness`.
8. **Line-Graph Distance Balancing (`Papers/arxiv_2209_11405/LineDistanceBalancing.lean`,
   Section 5.2)**:
   - General line-graph parameter and $\Omega(1 / \ell)$ soundness preservation (`lem_oldpara`,
     Lemma 5.1; `hasSoundness_hZ_lineDistBalancedCSS`, `lem_oldsound`,
     `lem_oldsound_of_hasOperatorSoundness`, Lemma 5.2), Corollary 5.3 (`thm_distbala`), and the
     intended-domain witness `lineDistBalancedCSS_gaugeFixed_rep2ParityCheck_witness`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2209.11405v3`) | Lean Module |
|:--- |:--- |
| Section 2 (Def. 2.1, Eq. 1, Fact 2.2, Def. 2.3, Eq. 2) | `Papers/arxiv_2209_11405/CSSDefs.lean` |
| Section 2 (Def. 2.4 fattening & $D_Q$, Lemma 2.5) | `Papers/arxiv_2209_11405/Preliminaries.lean` |
| Section 3.1–3.2 & Appendix A (Lemma 1.1, Claim 3.1, Cor. 3.2, Lemma 3.3, Def. 3.4, Lemma 3.5) | `Papers/arxiv_2209_11405/CheckProduct.lean` |
| Section 4 Theorem 4.5 & Appendix B (Random CSS codes) | `Papers/arxiv_2209_11405/RandomCSS.lean` |
| Section 4 & Appendix B (Eq. 4, Claim 4.1, Cor. 4.2, Lemma 4.3, Thm. 4.4, Thm. 1.2) | `Papers/arxiv_2209_11405/CheckProductLTC.lean` |
| Section 5.2–5.3 (Eq. 5–8, homological product & $Z$-soundness) | `Papers/arxiv_2209_11405/GaugeFixing.lean` |
| Section 5.1 & 5.3 (Gauge fixing, Table 3, Lemma 5.4, Lemma 5.5, Thm. 1.3) | `Papers/arxiv_2209_11405/DistanceBalancing.lean` |
| Section 5.2 (Lemma 5.1, Lemma 5.2, Cor. 5.3) | `Papers/arxiv_2209_11405/LineDistanceBalancing.lean` |
| Top-level paper umbrella | `Papers/arxiv_2209_11405.lean` |
