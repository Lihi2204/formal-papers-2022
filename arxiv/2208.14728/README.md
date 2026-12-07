# Conclusive Tree-Controlled Grammars (`arXiv:2208.14728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conclusive Tree-Controlled Grammars* by Dominika Klobučníková, Zbyněk Křivka, and Alexander Meduna (`arXiv:2208.14728`).

**Scope:** All definitions from Section 2 (union-free and extended union-free regular languages, unrestricted type-0 grammars, third Geffert normal form, ordered derivation trees with generative and conclusive parts, and conclusive / short-conclusive / long-conclusive tree-controlled grammars), Lemma 2.4 (third Geffert normal form), Examples 2.6 and 2.9, and Lemma 3.4 (1-nonterminal right-linear grammar for $\hat{R}$) are formalized and proved under standard Lean axioms. The four main Section 3 claims asserting ${}_{lc}L(H) \subseteq {}_{sc}L(H)$ and computational completeness of CTCGs (Theorem 3.1, Theorem 3.2, Corollary 3.3, and Theorem 3.5) do not hold as stated in `arXiv:2208.14728` and are formally disproved under standard Lean axioms via concrete counterexamples and a general CTCG pumping lemma; see [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Conclusive Tree-Controlled Grammars*
- **Author(s)**: Dominika Klobučníková, Zbyněk Křivka, Alexander Meduna
- **Copyright**: Copyright © 2022 Dominika Klobučníková, Zbyněk Křivka, Alexander Meduna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14728 (`arXiv:2208.14728`); DOI: https://doi.org/10.4204/EPTCS.367.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Each disproved claim below is established under all standing and local hypotheses of `arXiv:2208.14728` strictly under standard Lean axioms, paired with the joint non-vacuity witness `Papers.arxiv_2208_14728.standing_hypotheses_nonvacuous`.

1. **Theorem 3.1 (`thm:lcsc`, `main.tex:311-317`, `arXiv:2208.14728`)**: The stated inclusion ${}_{lc}L(H) \subseteq {}_{sc}L(H)$ quantifies over a single fixed CTCG $H = (G, R)$, while the proof passes to a different grammar $H_\Delta = (G_\Delta, R)$ obtained by adding $S \to S$. For a fixed $H$ without $S \to S$, such as `Papers.arxiv_2208_14728.thm31CTCG` with $P = \{S \to aA,\, A \to B,\, B \to C,\, C \to \varepsilon\}$ and $R = \{B\}^* \{C\}^*$, the unique derivation tree has $m_T = 1 < 2 = n_T$, giving $a \in {}_{lc}L(H)$ and ${}_{sc}L(H) = \emptyset$ (`Papers.arxiv_2208_14728.not_theorem_lcsc`, `Papers.arxiv_2208_14728.not_theorem_lcsc_unionFree`, `thm31CTCG_mem_longConclusiveLanguage`, `thm31CTCG_shortConclusiveLanguage_eq_zero`). Moreover, even passing to $H_\Delta$ works only for nonempty words (`Papers.arxiv_2208_14728.mem_shortConclusiveLanguage_addSelfLoop_of_ne_nil`): for $\varepsilon$, adding $S \to S$ leaves $m_T = 0$ unchanged while strictly increasing $n_T$, as witnessed by `Papers.arxiv_2208_14728.not_nil_mem_shortConclusiveLanguage_addSelfLoop`.
2. **Theorem 3.2 (`th:eq`), Corollary 3.3 (`cor:lcsc`), and Theorem 3.5 (`lemma:complexity`) (`main.tex:337-592`, `arXiv:2208.14728`)**: Because the conclusive condition regulates only levels strictly deeper than the deepest terminal leaf $m_T$, an arbitrarily large derivation tree admits a bounded-frontier-gap pumping operation (`derivationTree_pumping`, `Papers.arxiv_2208_14728.conclusiveLanguageOf_pumping`, `shortConclusiveLanguageOf_pumping`) that either pumps a safely shallow branching subtree strictly above $m_T$ ($\delta = 0$) or uniformly shifts the active cutset by $\Delta = (2M)!$ while keeping all new side subtrees strictly shallower than $m_T$ ($\delta = \Delta$). Hence neither $\mathbf{CTC}$ nor $\mathbf{sCTC}$ contains the recursively enumerable power-of-two language $\{a^{2^n} \mid n \ge 0\}$ (`Papers.arxiv_2208_14728.pow2Language_isType0`, `Papers.arxiv_2208_14728.conclusiveLanguageOf_ne_pow2Language`, `Papers.arxiv_2208_14728.not_isCTC_pow2Language`, `not_isShortCTC_pow2Language`), negating Theorem 3.2 (`Papers.arxiv_2208_14728.not_theorem_eq`), Corollary 3.3 (`Papers.arxiv_2208_14728.not_corollary_lcsc_ctc` for $\mathbf{CTC} \neq \mathbf{RE}$ and `Papers.arxiv_2208_14728.not_corollary_lcsc_shortCTC` for $\mathbf{sCTC} \neq \mathbf{RE}$), and Theorem 3.5 (`Papers.arxiv_2208_14728.not_theorem_complexity`), even when $R$ is an arbitrary (not necessarily regular) control language.
3. **Construction in the proof of Theorem 3.2 (`main.tex:348-368`, `arXiv:2208.14728`)**: Two independent issues arise in the Construction. First, line 351 writes $P_{\mathrm{Gen}} = \{p \in P_Q : \operatorname{occur}(\operatorname{rhs}(p), S') \ge 1\}$, omitting the form (i) terminal-generating productions $S \to uSa$. Second, even after restoring form (i) productions to $P_{\mathrm{Gen}}$, the erasing productions $P_{\mathrm{Era}} = \{A \to \bar{A}, B \to \bar{B}, \bar{A} \to \varepsilon, \bar{B} \to \varepsilon\}$ can be applied freely during the unregulated generative levels ($\le m_T$) to discard unmatched nonterminals before the conclusion begins. In `Papers.arxiv_2208_14728.paperConstruction_counterexample`, on the third-Geffert-normal-form grammar `singletonGeffertGrammar` with $L(Q) = \{a\}$, the 6-level tree `constructionCounterexampleTree` derives $aa \notin L(Q)$ with $m_T = 2$, $n_T = 3 > m_T$, and every conclusive level $3, 4, 5, 6$ in both $R = N_Q^* R_2^* R_3^*$ (`EUFREG`) and $\hat{R}$ (`UFREG`).
4. **Non-context-free witness**: Although $\mathbf{CTC} \subsetneq \mathbf{RE}$, CTCGs strictly extend context-free languages (`isCTC_of_isContextFree`): `abcCTCG_conclusiveLanguage` proves that $\{a^n b^n c^n \mid n \ge 1\} \in \mathbf{CTC}$ with union-free regular control language $\{A_2 B_2 C_2\}^*$.

Downstream results not formalized (depend on Theorem 3.2 / Construction): the four internal proof sub-claims *Claim (If)* (`main.tex:392`), *Claim (Only if)* (`main.tex:438`), *Claim (Long-conclusiveness)* (`main.tex:544`), and *Claim (Iff)* (`main.tex:555`) inside the proof of Theorem 3.2 (`th:eq`), whose soundness step (*Claim (Only if)*) is directly contradicted by `Papers.arxiv_2208_14728.paperConstruction_counterexample`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_14728.lean` | Public umbrella module re-exporting all submodules |
| `Papers/arxiv_2208_14728/Defs.lean` | Section 2 definitions (`UFREG`, `EUFREG`, type-0 grammars, 3rd Geffert NF, derivation trees, TCGs, CTCGs) |
| `Papers/arxiv_2208_14728/GeffertCancellation.lean` | Exact cancellation theorem for `ABBBA → ε` and `mkGeffertGrammar` bitstring characterization |
| `Papers/arxiv_2208_14728/GeffertPadding.lean` | Type-0 grammar binary encoding and padded domino system |
| `Papers/arxiv_2208_14728/GeffertNormalForm.lean` | Proof of Lemma 2.4 (`exists_thirdGeffertNormalForm`) |
| `Papers/arxiv_2208_14728/ExamplesAndRightLinear.lean` | Examples 2.6 and 2.9, Lemma 3.4 (`lemma_lin`), and `{a^n b^n c^n | n ≥ 1} ∈ CTC` |
| `Papers/arxiv_2208_14728/PumpingContext.lean` | One-hole derivation contexts, frontier bounds, short trees, and uniform `Δ`-belts |
| `Papers/arxiv_2208_14728/PumpingLemma.lean` | General CTCG / sCTCG bounded-gap pumping lemma |
| `Papers/arxiv_2208_14728/Refutations.lean` | Disproofs of Theorems 3.1, 3.2, Corollary 3.3, Theorem 3.5; `H_Δ` repair/counterexample; Construction counterexample; non-vacuity |

## Source-to-Lean Statement Map

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. 2.1 (`def:ufrl`, l. 145) | `IsUnionFreeRegular`, `IsUnionFreeRegular.isRegular` | Proved |
| Def. 2.2 (`def:eufrl`, l. 160) | `IsExtendedUnionFreeRegular`, `IsExtendedUnionFreeRegular.isRegular` | Proved |
| Observation (l. 176) | `pair_mem_eufreg_not_ufreg`, `pair_kstar_isUnionFreeRegular` | Proved |
| Def. 2.3 (`def:geffert`, l. 185) | `Type0Grammar`, `IsType0`, `GeffertNT`, `IsThirdGeffertNormalForm` | Proved |
| Lemma 2.4 (`lemma:geffert`, l. 197) | `exists_thirdGeffertNormalForm` | Proved |
| Def. 2.5 (l. 209), Def. 2.7 (`def:condition`, l. 280), Def. 2.8 (`def:conclang`, l. 285) | `DerivationTree`, `TreeControlledGrammar`, `ConclusiveCondition`, `IsCTC`, `IsShortCTC`, `IsLongCTC` | Proved |
| Example 2.6 (`ex:tcg`, l. 227) | `example26TCG`, `example26TreeAABB_spec`, `example26_tcgLanguage` | Proved |
| Example 2.9 (l. 301) | `example29CTCG`, `example29_conclusiveLanguage` | Proved |
| Theorem 3.1 (`thm:lcsc`, l. 311) | `not_theorem_lcsc`, `not_theorem_lcsc_unionFree`, `mem_shortConclusiveLanguage_addSelfLoop_of_ne_nil`, `not_nil_mem_shortConclusiveLanguage_addSelfLoop` | Disproved (+ partial `H_Δ` repair) |
| Theorem 3.2 (`th:eq`, l. 337) & Construction (l. 348) | `not_theorem_eq`, `not_isCTC_pow2Language`, `paperConstruction_counterexample` | Disproved |
| Corollary 3.3 (`cor:lcsc`, l. 564) | `not_corollary_lcsc_ctc`, `not_corollary_lcsc_shortCTC` | Disproved |
| Lemma 3.4 (`lemma:lin`, l. 572) | `rHat`, `rHat_isUnionFreeRegular`, `rHatGrammar`, `rHatGrammar_isRightLinear`, `rHatGrammar_card_NT`, `lemma_lin` | Proved |
| Theorem 3.5 (`lemma:complexity`, l. 586) | `not_theorem_complexity` | Disproved |

## Upstream Dependencies Reused

- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language`) and `Mathlib.Computability.DFA`
- `Cslib.Computability.Languages.RegularLanguage` (`Language.IsRegular` closure under `0`, `1`, `char`, `mul`, `kstar`, `iSup`, `top`)
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar` (`ContextFreeGrammar.produces_nonterminal_iff`, `ContextFreeGrammar.Derives.append`)
- `CslibFrontier.Computability.PostCorrespondence.Basic` and `CslibFrontier.Computability.PostCorrespondence.Rewrite`
- `CslibFrontier.Foundations.Data.List.Append`
