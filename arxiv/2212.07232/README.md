# Classical continued fractions for some multivariate polynomials generalizing the Genocchi and median Genocchi numbers (`arXiv:2212.07232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bishal Deb and Alan D. Sokal, *Classical continued fractions for some multivariate polynomials generalizing the Genocchi and median Genocchi numbers* (`arXiv:2212.07232v1`, `genocchi_v2c.tex`), in namespace `Papers.arxiv_2212_07232`.

## Formalization Notes

Discrepancies identified between `arXiv:2212.07232v1` (`genocchi_v2c.tex`) and the formalized results in `Papers/arxiv_2212_07232/` (each proved with a formal counterexample and adjusted formulation under standard Lean axioms):

1. **Theorem 4.7, eqs. `(4.23)`–`(4.24)` (`genocchi_v2c.tex:5077, 5085`) — exponent of $p_{+1}$ in $\alpha_{2k-1}$**:
   The printed T-fraction and formula `(4.24a)` give factor $p_{+1}^k$ in $\alpha_{2k-1}$ (for $1$-based $k \ge 1$), whereas the proof specialization in Section 7.5 ($a_k = p_{+1}^k y_1$ evaluated at $k - 1$) yields $p_{+1}^{k-1}$ (in $0$-based indexing at $2k + 1$, `pp₁ ^ k` rather than `pp₁ ^ (k + 1)`).
   - **Counterexample**: `Papers.arxiv_2212_07232.thm_4_7_printed_exponent_counterexample` (`Papers/arxiv_2212_07232/SecondTFraction.lean`), showing at $n = 1$ over $\mathbb{Z}$ with $p_{+1} = 2$ and all remaining parameters equal to $1$ that `secondPqPoly` gives `2` whereas the printed $p_{+1}^k$ formula gives coefficient `3` at $X^1$.
   - **Formalized statement**: `Papers.arxiv_2212_07232.secondPqPoly_tFraction` (`Papers/arxiv_2212_07232/SecondTFraction.lean`).

2. **Remark after Theorem 4.7, eq. `(4.25c)` (`genocchi_v2c.tex:5119`) — omitted $\lambda^2$ factor in $\delta_1$**:
   In `(4.25c)`, $\delta_1$ is printed as $z_{\mathrm{e}} z_{\mathrm{o}}$ without the factor $\lambda^2$ coming from the two fixed points in each record-antirecord pair under $\lambda^{\mathrm{cyc}(\sigma)}$ (and `(4.25a)` inherits the $p_{+1}^k \to p_{+1}^{k-1}$ shift from `(4.24a)`). The exact partial denominator is $\delta_1 = \lambda^2 z_{\mathrm{e}} z_{\mathrm{o}}$.
   - **Counterexample**: `Papers.arxiv_2212_07232.remark_4_7_printed_delta_counterexample` (`Papers/arxiv_2212_07232/SecondTFraction.lean`), showing at $n = 1$ over $\mathbb{Z}$ with $\lambda = 2$ and all other parameters equal to $1$ that `secondPqPoly` gives `6` whereas $\delta_1 = z_{\mathrm{e}} z_{\mathrm{o}}$ gives coefficient `3` at $X^1$.
   - **Formalized statement**: `Papers.arxiv_2212_07232.secondPqPoly_renounce_records_tFraction` (`Papers/arxiv_2212_07232/SecondTFraction.lean`).

3. **Corollary 4.9, eqs. `(4.29)`–`(4.30)` (`genocchi_v2c.tex:5238, 5251`) — prefactor and exponent of $p_{+1}$**:
   In `(4.29)`–`(4.30)`, the continued fraction prefactor is printed as $p_{+1} x_1 y_1$ and $\alpha_{2k}$ prints $p_{+1}^{k+1}$ (inherited from `(4.24a)`). Extracting $[\lambda^1]$ from the amended Theorem 4.7 yields prefactor $x_1 y_1$ and factor $p_{+1}^k$ in $\alpha_{2k}$ (`pp₁ ^ (k + 1)` in $0$-based indexing at $2k + 2$).
   - **Counterexample**: `Papers.arxiv_2212_07232.cor_4_9_printed_prefactor_counterexample` (`Papers/arxiv_2212_07232/SecondTFraction.lean`), showing at $n = 0$ (`DCycle 1`) over $\mathbb{Z}$ with $p_{+1} = 2$ and all other parameters equal to $1$ that `dcyclePqPoly` equals `1` rather than `2`.
   - **Formalized statement**: `Papers.arxiv_2212_07232.dcyclePqPoly_sFraction` (`Papers/arxiv_2212_07232/SecondTFraction.lean`).

4. **Lemma 6.6(d) (`genocchi_v2c.tex:7960–7964`) — missing rise-step hypothesis for even-index records**:
   Lemma 6.6(d) states that for even $i$, $i$ is a record if and only if $h_i = 0$ and $\xi_i = 0$. The backward implication requires that step $i$ be a rise ($s_i = +1$, equivalently $h_{i-1} = -1$); a fall step from height $1$ to $h_i = 0$ with $\xi_i = 0$ is not a record.
   - **Counterexample**: `Papers.arxiv_2212_07232.lemma_record_even_counterexample` (`Papers/arxiv_2212_07232/FirstLabels.lean`), exhibiting $\sigma = (1, 2) \in \mathfrak{D}_2$ (`DPerm 1`) at $1$-based index $i = 2$, where $h_2 = 0$ and $\xi_2 = 0$ while $2$ is not a record.
   - **Formalized statement**: `Papers.arxiv_2212_07232.isRecord_even_iff` (`Papers/arxiv_2212_07232/FirstLabels.lean`).

5. **Appendix A(a)–(c) (`genocchi_v2c.tex:12114, 12116, 12118`) — missing polynomiality loci for $\gamma_2 = N / D$**:
   - In item (c) (`genocchi_v2c.tex:12118`), $\gamma_2(x, y, \lambda) = N / D$ is claimed to be a polynomial in $\lambda$ iff $x = \pm 1$, $y = \pm 1$, or $x = y = 0$. Along the real quadratic locus $x + y = -1/2$ with $xy = -1$, we have $1 + xy = 0$, $D(x, y, \lambda) = -\frac{1}{4} \lambda(\lambda + 3)$, and $N(x, y, \lambda) = (2\lambda + 2) D(x, y, \lambda)$, so $\gamma_2 = 2\lambda + 2 \in \mathbb{R}[\lambda]$ while $\beta_1 \neq 0$.
   - In items (a) (`genocchi_v2c.tex:12114`) and (b) (`genocchi_v2c.tex:12116`), the algebraic divisibility $D \mid N$ over $\mathbb{R}[x]$ (resp. $\mathbb{R}[y]$) also holds on the terminating locus $y = 0 \wedge \lambda = 0$ (resp. $x = 0 \wedge \lambda = 0$), where $\beta_1 = 0$ makes $\gamma_2$ irrelevant for the J-fraction (`genocchi_v2c.tex:12212, 12229`).
   - **Counterexample & sharp characterizations**: `Papers.arxiv_2212_07232.xylam_gamma2_poly_lam_counterexample`, `Papers.arxiv_2212_07232.xylamDenPolyLam_dvd_iff`, `Papers.arxiv_2212_07232.xylamDenPolyX_dvd_iff`, and `Papers.arxiv_2212_07232.xylamDenPolyY_dvd_iff` (`Papers/arxiv_2212_07232/AppendixJFraction.lean`).

6. **Corollary 4.3, Remark 2 (`genocchi_v2c.tex:4524–4527`) — printed $\alpha_{2k-1}$ for D-permutations counted by number of cycles**:
   Specializing `(4.9)` to $x = u = w_{\mathrm{e}} = 1$ gives odd-index partial numerators $\alpha_{2k-1} = (\lambda + k - 1)(\lambda + k)$ (in $0$-based indexing at `2 * k + 1`, `(lam + k) * (lam + k + 1)`) and even-index partial numerators $\alpha_{2k} = k(\lambda + k)$ (at `2 * k + 2`, `(k + 1) * (lam + k + 1)`). Remark 2 instead prints $\alpha_{2k-1} = \alpha_{2k} = k(\lambda + k)$, which matches at $\lambda = 1$ (so $|{\mathfrak D}_{2n}| = h_{n+1}$ is unaffected) but differs at odd indices for general $\lambda$.
   - **Counterexample**: `Papers.arxiv_2212_07232.remark_4_3_2_printed_alpha_counterexample` (`Papers/arxiv_2212_07232/SecondTFraction.lean`), showing at $n = 1$ over $\mathbb{Z}$ with $\lambda = 2$ that $\sum_{\sigma \in \mathfrak{D}_2} 2^{\mathrm{cyc}(\sigma)} = 6$ whereas the printed formula gives coefficient $\alpha_1 = 3$ at $X^1$.
   - **Formalized statement**: `Papers.arxiv_2212_07232.dperm_cyc_sFraction` (`Papers/arxiv_2212_07232/SecondTFraction.lean`).

## Source & Attribution

- **Title**: *Classical continued fractions for some multivariate polynomials generalizing the Genocchi and median Genocchi numbers*
- **Author(s)**: Bishal Deb, Alan D. Sokal
- **Copyright**: Copyright © 2024 Bishal Deb, Alan D. Sokal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07232 (`arXiv:2212.07232v1`); DOI: https://doi.org/10.1016/j.aam.2024.102756; Advances in Applied Mathematics (Rank #207)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved definitions, constructions, lemmas, propositions, theorems, and corollaries across Sections 1–7 and Appendix A of `arXiv:2212.07232v1` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Open Conjectures and Open Problems**: The paper's stated open conjectures and open problems are formalized as explicit `Prop` definitions, and all equivalences, implications, specializations, and finite-order checks relating them are proved under standard Lean axioms:
  - Conjecture 4.1 (`secondTFracConjecture`), Conjecture 4.1' (`secondEquidistConjecture`), and their equivalence `secondTFracConjecture_iff_equidist` (`Papers/arxiv_2212_07232/SecondConjectures.lean`);
  - Conjecture 4.1'' (`secondTildeConjecture`) and its equivalence `secondTFracConjecture_iff_tilde`, alongside the proved theorem `secondTildeHatPoly_tFraction` (`Papers/arxiv_2212_07232/SecondConjectures.lean`);
  - Open Problem 4.4 (`openProblemDpermSFrac1`, `openProblemDpermSFrac2`) and all-`1` specializations `card_dperm_sFraction_eq_openProblemQuad1`, `card_dperm_sFraction_eq_openProblemQuad2` (`Papers/arxiv_2212_07232/SecondConjectures.lean`);
  - Conjecture 4.5 (`dcycleSFracConjecture`) and `secondTFracConjecture_imp_dcycle` (`Papers/arxiv_2212_07232/SecondConjectures.lean`);
  - Appendix A `λ = -1` conjecture (`xylamMinusOneConjecture`) and verification through `n ≤ 5` (`xylamMinusOneConjecture_le_five`, `Papers/arxiv_2212_07232/AppendixJFraction.lean`).
- **Source Discrepancies (`## Formalization Notes`)**: Six printed statement discrepancies in `arXiv:2212.07232v1` are documented in [Formalization Notes](#formalization-notes), each paired with a formal counterexample theorem and amended theorem under standard Lean axioms (`thm_4_7_printed_exponent_counterexample`, `remark_4_7_printed_delta_counterexample`, `cor_4_9_printed_prefactor_counterexample`, `lemma_record_even_counterexample`, `xylam_gamma2_poly_lam_counterexample`, and `remark_4_3_2_printed_alpha_counterexample`).

## Module Map

- `Papers/arxiv_2212_07232.lean` — Root module importing all 18 formalization modules.
- `Papers/arxiv_2212_07232/ContinuedFractions.lean` — S-, J-, and T-type formal continued fractions in `R⟦X⟧` (`sFraction`, `jFraction`, `tFraction`), even/odd contractions (Propositions 2.1–2.2, Corollary 2.3), and augmentation formulae (Lemma 2.4, Proposition 2.5).
- `Papers/arxiv_2212_07232/PermStats.lean` — 1-based parity on `Fin N`, record/antirecord/cycle classifications, Lemma 3.1, parity-refined statistics (`eareccpeak`, `nrcpeak`, etc.), variant `'` statistics, cycle valley minima (`minval`, `nminval`), cycle peak maxima (`maxpeak`, `nmaxpeak`), crossings/nestings/pseudo-nestings (§2.8), and `invCount`.
- `Papers/arxiv_2212_07232/DPerm.lean` — `DPerm n`, semiderangement subtypes (`DPermE`, `DPermO`, `DPermEO`, `DPermPure`), D-cycles (`DCycle`), Lemma 3.2 and hierarchy (3.1), reversal `dpermRev`, and odd/anti-D-permutation bijections (§1 Remark).
- `Papers/arxiv_2212_07232/Polynomials.lean` — Homogeneous `(p, q)`-integers `pqInt` (§3.3), statistic partition identities, and all multivariate generating polynomials of §§3–4 and Appendix A (`firstPoly`, `firstMasterPoly`, `firstPqPoly`, `randrianarivonyZengPoly`, `xylamPoly`, `secondConjPoly`, `secondPoly`, `secondTildePoly`, `secondMasterPoly`, `secondPqPoly`, `dcyclePoly`, etc.) with specialization bridges.
- `Papers/arxiv_2212_07232/Flajolet.lean` — Flajolet's master theorems for weighted and `(𝒜, ℬ, 𝒞)`-labeled Motzkin, Dyck, and Schröder paths (Theorems 5.1, 5.2, Corollary 5.3, Theorem 5.4).
- `Papers/arxiv_2212_07232/AlmostDyck.lean` — Almost-Dyck paths `AlmostDyckPath n` and `0`-Schröder paths `ZeroSchroderPath n` (§6.0), canonical bijections with `DyckPath`, `labeledAlmostDyckEquivLabeledSchroder`, master T-fraction `flajolet_labeled_almostDyck_tFraction`, and Catalan counts `C_n`, `C_{n+1}`.
- `Papers/arxiv_2212_07232/GenocchiNumbers.lean` — Secant/tangent S-fractions (§2.4), Seidel triangles, unsigned Genocchi numbers `g_n`, median Genocchi numbers `h_n`, flat median Genocchi numbers `h^\flat_{n+1}` (§2.5–2.6), binomial identities, and classical S/T-fractions.
- `Papers/arxiv_2212_07232/FirstLabels.lean` — First almost-Dyck path construction and step labels (§6.1–6.2, Lemmas 6.1–6.6), alternative labels (§6.5, Lemmas 6.7–6.11), and the counterexample and adjusted formulation for Lemma 6.6(d) (`lemma_record_even_counterexample`, `isRecord_even_iff`).
- `Papers/arxiv_2212_07232/InversionTable.lean` — Order-statistic indexing, LR/RL position-based and value-based inversion-table bijections, and parity-gluing equivalences (§6.3, §6.5, §7.2–7.3).
- `Papers/arxiv_2212_07232/FirstBijection.lean` — Step 3 of the first master bijection (`dpermEquivFirstLabeledAlmostDyck`) and Lemma 6.12 plus Step 3 of the value-based variant (`dpermEquivAltLabeledAlmostDyck`).
- `Papers/arxiv_2212_07232/FirstTFraction.lean` — First master T-fraction (Theorem 3.11), variant master T-fraction (Theorem 3.13), `(p, q)`-generalizations (Theorems 3.9, 3.12, Corollary 3.10), basic first T/S-fractions (Theorem 3.3, Corollaries 3.4, 3.5, 3.7, 3.8, Proposition 3.6), Randrianarivony–Zeng specializations, Genocchi/median-Genocchi enumerations, and Appendix A `λ = +1`.
- `Papers/arxiv_2212_07232/AppendixJFractionDP.lean` — Appendix A initial J-fraction polynomials `γ_0`, `β_1`, `γ_1`, `β_2 = D`, `N` and open-strand DP evaluation of `xylamPoly x y lam n` for `n ≤ 5`.
- `Papers/arxiv_2212_07232/AppendixJFraction.lean` — Appendix A J-fraction coefficient matching, non-polynomiality over `R[x, y, λ]`, §4 Footnote 7 T-fraction non-polynomiality, 8-row specialization table, sharp polynomiality `iff` characterizations with counterexample `xylam_gamma2_poly_lam_counterexample`, `λ = -1` conjecture (`xylamMinusOneConjecture`) with check for `n ≤ 5`, and `x = 0`, `y = 0` specializations.
- `Papers/arxiv_2212_07232/SecondLabels.lean` — Pair labels `SecondRiseLabel`, `SecondFallLabel`, Step 2 label identities (§7.2, Lemmas 7.1–7.5), and Step 4 crossing/nesting translation (Lemma 7.6).
- `Papers/arxiv_2212_07232/SecondBijection.lean` — Step 3 bipartite-digraph history reconstruction (`dpermEquivSecondLabeledAlmostDyck`), cycle-peak closing bijection (Lemma 7.7), and cycle-closer gauge equivalence `secondLabeledCycleGaugeEquiv`.
- `Papers/arxiv_2212_07232/SecondTFractionMaster.lean` — Cycle-partition, reversal (`dpermRev`), and cycle-valley-minimum identities, second master T-fraction (`secondMasterPoly_tFraction`, Theorem 4.10), and §7.5 Remark 2 variant (`secondMasterPolyVariant_tFraction`).
- `Papers/arxiv_2212_07232/SecondTFraction.lean` — Second `(p, q)` T/S-fractions and D-cycle S-fractions (Theorem 4.7, Remark L5119, Corollaries 4.8–4.9) and basic specializations (Theorem 4.2, Corollaries 4.3, 4.6, Pan/Randrianarivony–Zeng/Han cycle S-fractions, Genocchi and median-Genocchi counts), together with formal counterexamples and adjusted formulations for Theorem 4.7, Remark L5119, Corollary 4.9, and Corollary 4.3 Remark 2.
- `Papers/arxiv_2212_07232/SecondConjectures.lean` — Conjectures 4.1, 4.1', 4.1'', 4.5, Open Problem 4.4, their proved equivalences/implications/specializations, unconditional `secondTildeHatPoly_tFraction`, and Appendix A `x = +1` and `y = +1` T/J-fractions.
- `## Formalization Notes` — Detailed documentation of the six verified source discrepancies, counterexamples, and amended theorems.
