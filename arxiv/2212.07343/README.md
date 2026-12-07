# Formalization of `arXiv:2212.07343v3` — *Universal characters twisted by roots of unity*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Seamus P. Albion, *Universal characters
twisted by roots of unity*, `arXiv:2212.07343v3` (*Algebr. Comb.* 6 (2023), no. 6, 1653–1676; DOI
`10.5802/alco.320`).

- **Root module**: `Papers/arxiv_2212_07343.lean` (`Papers.arxiv_2212_07343`)
- **Axiom & coverage status**: Zero `sorry`s and zero external axioms (`propext`,
  `Classical.choice`, `Quot.sound` — proved strictly under standard Lean axioms). 100% of compiled
  definitions, lemmas, propositions, theorems, corollaries, remarks (including the remark after
  Proposition 3.5 at `main.tex:854–856` regarding $\mathrm{o}_\lambda$ and $\mathrm{sp}_\lambda$),
  worked examples, and footnotes in `main.tex` (`arXiv:2212.07343v3`)
  are formalized. Two localized statement discrepancies (Lemma 4.8 and Lemma 4.9) are accompanied
  by compiling counterexamples and sharp amended theorems (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Universal characters twisted by roots of unity*
- **Author(s)**: Seamus P. Albion
- **Copyright**: Copyright © 2022 Seamus P. Albion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07343 (`arXiv:2212.07343v3`); DOI: https://doi.org/10.5802/alco.320; Algebr. Comb. 6 (2023), no. 6, 1653–1676
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: `main.tex` — Seamus P. Albion, *Universal characters twisted
by roots of unity*, `arXiv:2212.07343v3` (*Algebr. Comb.* 6 (2023), no. 6, 1653–1676; DOI
`10.5802/alco.320`).

These notes record the two localized statement discrepancies identified in `main.tex`
(together with compiling Lean 4 counterexamples and sharp amended theorems proved under standard
Lean axioms), clarify the scope of Proposition 3.5 and its immediately following remark, and
document the paper's two author footnotes and minor proof-display typos.

---

### Note 1 (Omitted $t$-Core Symmetry Hypotheses in Lemma 4.8)

1. **Source location**: `main.tex`, Section 4, Lemma 4.8 (lines 1033–1036) and proof (lines 1051, 1077).
2. **Discrepancy explanation**:
   The statement of Lemma 4.8 asserts that $(-1)^{\varepsilon^\bullet_{\lambda;nt}}\,\mathrm{sgn}(w_t(\lambda; nt))$ for $\bullet \in \{\mathrm{o}, \mathrm{sp}, \mathrm{so}\}$ is independent of $n$ for all $nt \ge \ell(\lambda)$, without explicitly stating the $t$-core symmetry assumption ($\mathrm{core}_t(\lambda)$ orthogonal, symplectic, or self-conjugate, respectively). Its proof explicitly invokes $\mathrm{core}_t(\lambda)$ being orthogonal (`main.tex:1051, 1077`). Without that hypothesis, the step parity fails and the combined sign can flip between $n_1 = 1$ and $n_2 = 2$:
   - Orthogonal ($\bullet = \mathrm{o}$): $t = 3$, $\lambda = (1)$ ($\mathrm{core}_3((1)) = (1)$, not orthogonal), $n_1 = 1 \mapsto +1$ vs. $n_2 = 2 \mapsto -1$.
   - Symplectic ($\bullet = \mathrm{sp}$): $t = 4$, $\lambda = (2)$ ($\mathrm{core}_4((2)) = (2)$, not symplectic), $n_1 = 1 \mapsto -1$ vs. $n_2 = 2 \mapsto +1$.
   - Odd-orthogonal ($\bullet = \mathrm{so}$): $t = 3$, $\lambda = (2)$ ($\mathrm{core}_3((2)) = (2)$, not self-conjugate), $n_1 = 1 \mapsto -1$ vs. $n_2 = 2 \mapsto +1$.
3. **Compiling Lean 4 counterexamples** (`Papers/arxiv_2212_07343/SignLemmas.lean`):
   - `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_orthogonal`
   - `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_symplectic`
   - `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_oddOrthogonal`
4. **Sharp amended theorems** (`Papers/arxiv_2212_07343/SignLemmas.lean`):
   - `Papers.arxiv_2212_07343.sign_epsOrthogonal_mul_runnerSortPerm_eq` (requires `(lam.macdonaldCore t).IsOrthogonalDiagram`)
   - `Papers.arxiv_2212_07343.sign_epsSymplectic_mul_runnerSortPerm_eq` (requires `(lam.macdonaldCore t).IsSymplecticDiagram`)
   - `Papers.arxiv_2212_07343.sign_epsOddOrthogonal_mul_runnerSortPerm_eq` (requires `(lam.macdonaldCore t).transpose = lam.macdonaldCore t`)

---

### Note 2 (Spurious `+ 1` Constant in the Sum-Index Formula of Lemma 4.9)

1. **Source location**: `main.tex`, Section 4, Lemma 4.9 (lines 1094–1100; specifically line 1097).
2. **Discrepancy explanation**:
   When $r + s + z \equiv 0 \pmod{t}$, $\lambda_i - i \equiv r \pmod{t}$, and $\mu_j - j \equiv s \pmod{t}$, line 1097 prints
   $$\frac{\lambda_i + \mu_j - i - j + z}{t} = \lambda^{(r)}_k + \mu^{(s)}_\ell - k - \ell - 2n + 1 + m_r(\lambda; nt) + m_s(\mu; nt) + \frac{r + s + z}{t}.$$
   Expanding $\lambda_i + nt - i = \xi^{(r)}_k t + r$ with $\xi^{(r)}_k = \lambda^{(r)}_k + m_r(\lambda; nt) - k$ and $\mu_j + nt - j = \pi^{(s)}_\ell t + s$ with $\pi^{(s)}_\ell = \mu^{(s)}_\ell + m_s(\mu; nt) - \ell$ (1-based indices) gives
   $$\frac{\lambda_i + \mu_j - i - j + z}{t} = \lambda^{(r)}_k + \mu^{(s)}_\ell - k - \ell - 2n + m_r(\lambda; nt) + m_s(\mu; nt) + \frac{r + s + z}{t},$$
   with **no** `+ 1` summand. (In the formalization's 0-based indices $i_0 = i - 1, k_0 = k - 1$, $-(k_0 + 1) - (\ell_0 + 1)$ matches $-k - \ell$.) At $t = 2, n = 1, i_0 = j_0 = 0, r = s = 1, z = 0$ (where $m_1 = 1$, forcing $k_0 = \ell_0 = 0$), both for $\lambda = \mu = \emptyset$ (LHS $= -1$, printed RHS $= 0$) and for $\lambda = \mu = (2)$ (LHS $= 1$, printed RHS $= 2$), no indices satisfy the printed `+ 1` formula.
3. **Compiling Lean 4 counterexamples** (`Papers/arxiv_2212_07343/CoreLemmas.lean`):
   - `Papers.arxiv_2212_07343.counterexample_lem_phi_sum_printed_bot`
   - `Papers.arxiv_2212_07343.counterexample_lem_phi_sum_printed_nonempty`
4. **Sharp amended theorems** (`Papers/arxiv_2212_07343/CoreLemmas.lean`):
   - `Papers.arxiv_2212_07343.quotient_sum_index_eq`
   - `Papers.arxiv_2212_07343.quotient_sum_index_exists`

---

### Proposition 3.5 and Following Remark (`main.tex:840–856`)

- **Proposition 3.5 (`main.tex:840–852`, Section 5.6 `1528–1556`)**: States the $\omega$/$\varphi_t$ commutation sign identity for skew Schur functions $s_{\lambda/\mu}$ (`main.tex:843–846`) and universal odd-orthogonal characters $\mathrm{so}_\lambda$ (`main.tex:848–851`). Both hold unconditionally over every commutative ring $R$ and are formalized in `Papers.arxiv_2212_07343.omega_frobeniusSplit_of_stableSkewSchur` (`SkewAndLittlewood.lean`) and `Papers.arxiv_2212_07343.omega_frobeniusSplit_univOddOrthogonal` (`ClassicalDualitySigns.lean`).
- **Remark after Proposition 3.5 (`main.tex:854–856`)**: Immediately following Proposition 3.5, the paper remarks that the second relation does not hold with $\mathrm{so}_\lambda$ replaced by $\mathrm{sp}_\lambda$ or $\mathrm{o}_\lambda$ as written since $\omega \mathrm{so}_\lambda^- = \mathrm{so}_{\lambda'}^-$. In `ClassicalDualitySigns.lean`, we formalize the odd-$t$ commutation identities for $\mathrm{o}_\lambda$ and $\mathrm{sp}_\lambda$ (`main.tex:689`: `omega_frobeniusSplit_univOrthogonal_of_odd`, `omega_frobeniusSplit_univSymplectic_of_odd`), exact even-$t$ necessary-and-sufficient characterizations when `(2 : R) ≠ 0` (`omega_frobeniusSplit_univOrthogonal_iff_of_even`, `omega_frobeniusSplit_univSymplectic_iff_of_even`), concrete $t = 2$ non-commutation witnesses confirming the author's remark (`remark_prop_signs_univOrthogonal_ne` at $\lambda = (2)$, `remark_prop_signs_univSymplectic_ne` at $\lambda = (1, 1)$), and the joint standing-hypothesis witness `prop_signs_standing_nonvacuity`.

### Author Footnotes and Minor Proof-Display Typos

- **Footnote 1 (`main.tex:798–801`, Theorem 3.4)**: The source notes a sign-exponent correction in $\varepsilon^{\mathrm{so}}_{\lambda; nt}$ replacing Ayyer–Kumari's lower summation limit $\lfloor t/2 \rfloor$ (Ayyer–Kumari, Theorem 2.17) with $\lfloor (t+1)/2 \rfloor$. Verified in `Papers.arxiv_2212_07343.frobeniusSplit_univOddOrthogonal_footnote1_witness` at $\lambda = \emptyset, t = 3, n = 1$ (where the corrected exponent gives $+1$ matching $\varphi_3(\mathrm{so}_\emptyset) = 1$, while $\lfloor t/2 \rfloor$ gives $-1$).
- **Footnote 2 (`main.tex:1739–1741`, Theorem 6.3, third factorization identity)**: When $\lambda_{n+1} = 0$ (0-indexed `lam.rowLen n = 0`), the second summand of the third identity of Theorem 6.3 vanishes identically because its last row index drops to $-1$, recovering the single-term identity of Ayyer–Behrend without an extra $(1 + \delta_{0, \lambda_{n+1}})$ factor. Verified in `Papers.arxiv_2212_07343.univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero` and `Papers.arxiv_2212_07343.univRational_eq_univSymplectic_mul_univOrthogonal_of_colLen_le`.
- **Minor proof-display typos (theorem statements unaffected)**:
  - `main.tex:1107–1109` (proof of Lemma 4.9 Part 1): writes $-\mu_j - i + j$ (equivalent to $-\mu_j + j - i$) in the numerator on line 1107, and prints $+\pi^{(s)}_\ell$ on line 1108 and $+\mu^{(s)}_\ell$ on line 1109 instead of $-\pi^{(s)}_\ell$ and $-\mu^{(s)}_\ell$; the lemma statement (`main.tex:1089`) is unaffected.
  - `main.tex:1662` (Section 6.1 example): displays $q\varphi_t(\dots) + q^3\varphi_t(\dots)$ instead of $q\varphi_2(\dots) + q^3\varphi_2(\dots)$ on the first line of the evaluation of $\varphi_2^q s_{(4,4)/(1)}$.
  - `main.tex:1788, 1801` (proof of Theorem 6.3, second factorization identity): prints $\lambda_{-i-j+1}$ with subscript $i$ omitted in the $(2,1)$-block of the $2n \times 2n$ matrix display (intended $\lambda_i - i - j + 1$).

## Mathematical Overview & Reusable Foundations

All theorems are stated on canonical `Mathlib`, `TauCeti`, and paper-independent `PaperLib` carriers:
- **Young-diagram combinatorics** (`PaperLib.Combinatorics.Young.{CoreTranspose,RibbonTiling,RowLens,RunnerPerm}`): finite $N$-bead beta sets, runner counts $m_r(\lambda; N)$, runner-sorting permutations $w_t(\lambda; N)$, $t$-cores, Macdonald $t$-quotients $\lambda^{(r)}$, ribbon decompositions and heights/signs, and transpose involution on cores and quotients.
- **Symmetric functions and universal characters** (`PaperLib.Combinatorics.SymmetricFunction.{FrobeniusSplit,RationalCharacter,UniversalCharacter}`): Frobenius splitting endomorphism $\varphi_t : \Lambda_R \to \Lambda_R$, deformed extra-variable splitting $\varphi_t^q$, root-of-unity specialization $(X, \zeta X, \dots, \zeta^{t-1} X)$, and Jacobi–Trudi realizations of Koike–Terada universal classical characters ($\mathrm{o}_\lambda, \mathrm{sp}_\lambda, \mathrm{so}_\lambda, \mathrm{so}^-_\lambda$) and Koike's rational character $\mathrm{rs}_{\lambda,\mu}$ integrally over any commutative ring $R$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 worked example (`L337–407`) | `SignLemmas.lean` | `workedExample_sec2_betaSet`, `workedExample_sec2_tCore`, `workedExample_sec2_macdonaldQuot`, `workedExample_sec2_sign_runnerSortPerm` |
| Sec. 2 Lemma 2.1 (`L416–439`) | `CoreLemmas.lean` | `isRibbonTileable_iff_tCore_and_quotient`, `isRibbonTileable_bot_iff_tCore_eq_bot`, `runnerCount_eq_of_isRibbonTileable` |
| Sec. 2 specialization (Eq. (2.13), `L665–670`) | `SkewAndLittlewood.lean` | `aeval_twistedVars_diagramSchurPoly` |
| Sec. 3 Theorem 3.1 (`L700–707`; Sec. 5.1 `L1125–1162`) | `SkewAndLittlewood.lean` | `frobeniusSplit_of_stableSkewSchur`, `frobeniusSplit_of_stableSchur_shapePartition`, `aeval_twistedVars_skewSchurPoly` |
| Sec. 3 Theorem 3.2 (`L739–761`; Sec. 5.3 `L1256–1406`) | `Defs.lean`, `BlockMinors.lean`, `RunnerEntries.lean`, `OrthogonalFactorization.lean` | `epsOrthogonal`, `pairedRunnerBlock_det_eq`, `frobeniusSplit_univOrthogonal_block_entry`, `frobeniusSplit_univOrthogonal` |
| Sec. 5.2 worked example (`L1164–1253`) | `OrthogonalFactorization.lean` | `example42Diagram`, `example42Core`, `example42W`, `example42Diagram_tCore`, `example42Diagram_runnerSortPerm`, `example42Diagram_macdonaldQuot`, `frobeniusSplit_univOrthogonal_example42` |
| Sec. 3 Theorem 3.3 (`L763–784`; Sec. 5.4 `L1408–1455`) | `Defs.lean`, `SymplecticFactorization.lean` | `epsSymplectic`, `degreeSignAlgEquiv_univOrthogonal`, `antipodeAlgEquiv_univOrthogonal`, `frobeniusSplit_univSymplectic`, `frobeniusSplit_univSymplectic_witness` |
| Sec. 3 Theorem 3.4 & Footnote 1 (`L786–810`; Sec. 5.5 `L1457–1526`) | `Defs.lean`, `BlockMinors.lean`, `RunnerEntries.lean`, `OddOrthogonalFactorization.lean` | `epsOddOrthogonal`, `frobeniusSplit_univOddOrthogonal_block_entry`, `frobeniusSplit_univOddOrthogonal`, `frobeniusSplit_univOddOrthogonal_footnote1_witness`, `frobeniusSplit_univOddOrthogonal_witness` |
| Sec. 3 $\mathrm{BC}_n$ specialization remark (`L828–834`) | `ClassicalDualitySigns.lean` | `bcLaurentSpecialization_univRational_pair`, `bcLaurentSpecialization_frobeniusSplit_univOrthogonal`, `bcLaurentSpecialization_frobeniusSplit_univSymplectic`, `bcLaurentSpecialization_frobeniusSplit_univOddOrthogonal` |
| Sec. 3 Proposition 3.5 (`L840–852`; Sec. 5.6 `L1528–1556`) & Remark (`L854–856`) | `SkewAndLittlewood.lean`, `ClassicalDualitySigns.lean` | `omega_frobeniusSplit_of_stableSkewSchur`, `omega_frobeniusSplit_univOddOrthogonal`, `omega_frobeniusSplit_univOrthogonal_of_odd`, `omega_frobeniusSplit_univSymplectic_of_odd`, `omega_frobeniusSplit_univOrthogonal_iff_of_even`, `omega_frobeniusSplit_univSymplectic_iff_of_even`, `remark_prop_signs_univOrthogonal_ne`, `remark_prop_signs_univSymplectic_ne`, `prop_signs_standing_nonvacuity` |
| Sec. 4 Lemma 4.1 & Corollary 4.2 (`L863–883`) | `CoreLemmas.lean` | `betaSet_complement_reversal`, `runnerCount_add_runnerCount_transpose`, `tCore_transpose_and_macdonaldQuot_transpose` |
| Sec. 4 Lemma 4.3 (Eq. (4.1), `L888–898`) | `CoreLemmas.lean` | `isFrobeniusAsymmetric_tCore_iff_runnerCount`, `isOrthogonalDiagram_tCore_iff_runnerCount`, `isSymplecticDiagram_tCore_iff_runnerCount`, `transpose_tCore_eq_self_iff_runnerCount` |
| Sec. 4 Lemma 4.4 (Eqs. (4.2)–(4.4), `L901–916`) | `CoreLemmas.lean` | `durfee_tCore_eq_sum_runnerCount_sub`, `durfee_tCore_eq_sum_orthogonal`, `durfee_tCore_eq_sum_symplectic`, `durfee_tCore_eq_sum_selfConjugate` |
| Sec. 4 Lemma 4.5 (`L920–941`) | `SignLemmas.lean` | `ribbonSign_eq_runnerSortPerm_mul` |
| Sec. 4 Lemma 4.6 (`L944–967`) | `SignLemmas.lean` | `ribbonSign_mul_ribbonSign_transpose` |
| Sec. 4 Lemma 4.7 & TikZ example (`L970–1029`) | `SignLemmas.lean` | `sign_runnerSortPerm_mul_transpose_of_isOrthogonal_or_isSymplectic`, `workedExample_lem_signs2_tikz` |
| Sec. 4 Lemma 4.8 (`L1033–1079`) | `SignLemmas.lean` | `sign_runnerSortPerm_succ_mul`, `sign_epsOrthogonal_mul_runnerSortPerm_eq`, `sign_epsSymplectic_mul_runnerSortPerm_eq`, `sign_epsOddOrthogonal_mul_runnerSortPerm_eq`, `counterexample_lem_sign_invariance_{orthogonal,symplectic,oddOrthogonal}` *(Note 1)* |
| Sec. 4 Lemma 4.9 (`L1083–1112`) | `CoreLemmas.lean` | `quotient_diff_index_eq`, `quotient_diff_index_exists`, `quotient_sum_index_eq`, `quotient_sum_index_exists`, `counterexample_lem_phi_sum_printed_{bot,nonempty}` *(Note 2)* |
| Sec. 6.1 Theorem 6.1 & Proposition 6.2 (`L1565–1645`) | `SkewAndLittlewood.lean` | `tCore_eq_horizontal_iff_colLen_le_one`, `frobeniusSplitPoly_of_stableSchur_eq`, `aeval_snoc_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic`, `aeval_snoc_twistedVars_diagramSchurPoly` |
| Sec. 6.1 skew vanishing & `(4,4)/(1)` example (`L1649–1667`) | `SkewAndLittlewood.lean` | `frobeniusSplitPoly_of_stableSkewSchur_eq_zero_of_forall_not_isRibbonTileable`, `frobeniusSplitPoly_two_fourFour_div_one_eq_zero` |
| Sec. 6.2 hook Schur factorization (`L1681–1702`) | `Defs.lean`, `SkewAndLittlewood.lean` | `supersymAlgHom`, `supersymHsymmZ`, `hookSkewSchur`, `frobeniusSplitSupersym`, `frobeniusSplitSupersym_comp_supersymAlgHom`, `supersymAlgHom_frobeniusSplit_of_stableSkewSchur`, `frobeniusSplitSupersym_hookSkewSchur` |
| Sec. 6.3 Theorem 6.3, Footnote 2 & $\mathrm{BC}_n$ remark (`L1704–1848`) | `Defs.lean`, `RationalFactorization.lean` | `shiftOnesDiagram`, `takeRowsDiagram`, `dropFirstRowDiagram`, `predRowsTuple`, `predRowsDiagram`, `univRational_self_eq_mul`, `univRational_shiftOnesDiagram_eq_mul`, `univRational_takeRows_add_predRows_eq_mul`, `univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero`, `univRational_eq_univSymplectic_mul_univOrthogonal_of_colLen_le`, `univRational_takeRows_add_predRowsDiagram_eq_mul`, `univRational_shiftOnes_takeRows_add_eq_mul`, `bcLaurentSpecialization_eq_CK1`–`CK4`, `rationalFactorization_threeTwoOne_witness` |

## Verification

All modules in `Papers.arxiv_2212_07343` compile cleanly with zero warnings, zero `sorry`s, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for full details on Notes 1–2, Proposition 3.5 and its following remark, the author footnotes, and minor proof-display typos.
