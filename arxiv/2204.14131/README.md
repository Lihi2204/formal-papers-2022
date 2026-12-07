# Formalization of `arXiv:2204.14131v2`: *Compound conditionals as random quantities and Boolean algebras*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2204.14131v2`, lines 1–1692 up to `\end{document}`). Every counterexample and amended statement is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 3.2 (`main.tex:501–507`, `arXiv:2204.14131v2`)

- **Compiled statement**: Lemma 3.2 states that for every term $t \in \mathbb{T}(A)$ and every atom $w \in \Omega$, the $w$-reduct satisfies syntactic term equalities
  $$(\neg t)^w = \neg t^w, \qquad (t \land s)^w = t^w \land s^w, \qquad (t \lor s)^w = t^w \lor s^w.$$
- **Note**: Because step (2) of Definition 3.1 (`main.tex:485–493`) applies the constant-reduction rules ($\neg 1 := 0$, $\neg 0 := 1$, $1 \land r := r$, $0 \land r := 0$, $1 \lor r := 1$, $0 \lor r := r$) until no further reduction is possible, the top-level connective collapses whenever a subreduct reduces to $0$ or $1$. For example, on $A = \mathcal{P}(\{0, 1\})$ at atom $w = \{0\}$, taking $t = (\{0\} \mid \{0\})$ and $s = (\{1\} \mid \{1\})$ gives $t^w = 1$ and $s^w = s$, so:
  - $(\neg t)^w = 0 \neq \neg 1 = \neg t^w$,
  - $(t \land s)^w = s \neq 1 \land s = t^w \land s^w$,
  - $(t \lor s)^w = 1 \neq 1 \lor s = t^w \lor s^w$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_14131.errata_lemma_3_2_compl`, `Papers.arxiv_2204_14131.errata_lemma_3_2_inf`, and `Papers.arxiv_2204_14131.errata_lemma_3_2_sup` in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean).
- **Formalization**: Express structural commutation using the one-step constant-elimination operators `normCompl`, `normInf`, and `normSup` (`Reducts.lean`), proved in `Papers.arxiv_2204_14131.reduct_compl`, `reduct_inf`, and `reduct_sup`. Up to semantic equivalence of random quantities, `normCompl`, `normInf`, and `normSup` still agree with `.compl`, `.inf`, and `.sup` (`randQty_normCompl`, `randQty_normInf`, `randQty_normSup` in [`Prevision.lean`](Papers/arxiv_2204_14131/Prevision.lean)), preserving all downstream proofs.

---

### 2. Example 3.9 (`main.tex:795`, `arXiv:2204.14131v2`)

- **Compiled statement**: For $t = (a \mid b) \land ((c \mid d) \lor \neg(e \mid f))$, the first piecewise branch of $X_t(w)$ at `main.tex:795` reads:
  $$1, \quad \text{if } w \models ab(cd \lor \bar{e}b).$$
- **Note**: The final literal $\bar{e}b$ repeats $b$ in place of $f$ (the intended formula is $w \models ab(cd \lor \bar{e}f)$, matching the LaTeX comment on `main.tex:795` and line 781). On $A = \mathcal{P}(\{0, 1\})$ with the strictly positive uniform conditional probability and $w = \{0\}$, $a = b = \{0\}$, $c = \emptyset$, $d = e = f = \{1\}$, one has $w \models ab(cd \lor \bar{e}b)$, whereas $t^w = 1 \land (s_1 \lor \neg 0)$ evaluates to $X_t(w) < 1$ because $w \models \bar{f}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_14131.errata_ex3_9` in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean).
- **Formalization**: `Papers.arxiv_2204_14131.ex3_9_randQty` in [`Prevision.lean`](Papers/arxiv_2204_14131/Prevision.lean) formalizes all nine branches of Example 3.9 with the corrected first-branch guard `w \models ab(cd \lor \bar{e}f)`.

---

### 3. Proposition 4.3 (`main.tex:905`, `arXiv:2204.14131v2`)

- **Compiled statement**: For $t \in \mathbb{T}(A)$, a subterm $s$ of $t$, and $s' \in \mathbb{T}(A)$ satisfying $\mathbf{b}(s) = \mathbf{b}(s')$ and $X_{s^w} = X_{s'^w}$ for all $w \models \mathbf{b}(s)$, letting $t'$ be obtained by uniformly replacing $s$ by $s'$ in $t$, Proposition 4.3 asserts $X_t = X_{t'}$.
- **Note**: Read literally for a *single* fixed conditional probability $P$, the hypotheses $\mathbf{b}(s) = \mathbf{b}(s')$ and $X_{s^w} = X_{s'^w}$ under $P$ do not imply $X_t = X_{t'}$ under $P$: changing the conditioning context in a surrounding term $t = s \land u$ re-weights atoms outside $\mathbf{b}(s)$ or merges reductions conditioned on combinations with $u$. On $A = \mathcal{P}(\{0, 1, 2, 3\})$ with the strictly positive uniform conditional probability $P$, taking $p_1 = (\{1\} \mid \{1, 2\})$, $p_2 = (\{2\} \mid \{2, 3\})$, $p_3 = (\{3\} \mid \{1, 3\})$, $r_1 = (p_1 \land p_2) \lor (p_2 \land p_3) \lor (p_3 \land p_1)$, $r_2 = \neg r_1$, $c_0 = (\{0\} \mid \top)$, $s = c_0 \land r_1$, $s' = c_0 \land r_2$, and $u = p_1$, one has $\mathbf{b}(s) = \mathbf{b}(s') = \top$ and $X_{s^w} = X_{s'^w}$ under $P$ for all atoms $w$, yet $X_{s \land u}(\{0\}) = 1/3 \neq 1/6 = X_{s' \land u}(\{0\})$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_14131.errata_prop_4_3_substi` in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean) (including strict positivity of $P$).
- **Formalization**: In the paper's intended application (`main.tex:965–977`, constructing the congruence $\equiv$ for $\mathcal{T}(\mathbf{A})$), equivalence means $X_s = X_{s'}$ across *all* conditional probabilities $P$. [`Properties.lean`](Papers/arxiv_2204_14131/Properties.lean) proves the universal-quantified version (`randQty_replaceSubterm_eq_of_forall` and `randQty_replaceSubterm_eq_of_forall_reduct`) as well as the fixed-$P$ version under syntactic $w$-reduct equality (`randQty_replaceSubterm_eq_of_reduct`). Theorem 4.5 (`CondRandAlgebra`) and all downstream results in Sections 4–6 hold without modification.

---

### 4. Example 5.5 (`main.tex:1113, 1118`, `arXiv:2204.14131v2`)

- **Compiled statement**: Continuing Example 3.9 for $t = (a \mid b) \land ((c \mid d) \lor \neg(e \mid f))$, the seven-term expansion of $P^*(t)$ at `main.tex:1113–1119` prints:
  - Line 1113: $P(abcd \lor \bar{e}f) \mid b \lor d \lor f)$ (missing opening parenthesis before $cd \lor \bar{e}f$ and unmatched right parenthesis before $\mid$), and
  - Line 1118: $(1 - P(e \mid f)) \cdot P(ab\bar{c}d \mid b \lor d \lor f)$ (omitting $\bar{f}$ in the sixth summand).
- **Note**: Compare with Example 3.9 lines 795, 799 and the commented draft at line 1099: the intended first summand is $P(ab(cd \lor \bar{e}f) \mid b \lor d \lor f)$ and the intended sixth summand is $(1 - P(e \mid f)) \cdot P(ab\bar{c}d\bar{f} \mid b \lor d \lor f)$. Both omissions individually break the identity on $A = \mathcal{P}(\{0, 1\})$ with the strictly positive uniform conditional probability.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_14131.errata_ex5_5` in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean).
- **Formalization**: `Papers.arxiv_2204_14131.ex5_5_termProb` in [`Probability.lean`](Papers/arxiv_2204_14131/Probability.lean) proves the exact seven-term expansion.

---

### 5. Appendix A2, Proposition 4.4(6) (`main.tex:1287`, `arXiv:2204.14131v2`)

- **Compiled statement**: When restating Proposition 4.4 in Appendix A2 (`main.tex:1287`), item (6) prints
  $$X_{t \lor (s \land r)} = X_{(t \land s) \lor (t \lor r)}.$$
- **Note**: This is a typographical swap relative to Section 4 (`main.tex:953`), where Proposition 4.4(6) correctly states distributivity $X_{t \land (s \lor r)} = X_{(t \land s) \lor (t \land r)}$. On $A = \mathrm{Bool}$, taking $t = s = (\mathrm{false} \mid \mathrm{true})$ and $r = (\mathrm{true} \mid \mathrm{true})$ gives $X_{t \lor (s \land r)}(\mathrm{true}) = 0 \neq 1 = X_{(t \land s) \lor (t \lor r)}(\mathrm{true})$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_14131.errata_appA2_prop_4_4_6` in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean).
- **Formalization**: `Papers.arxiv_2204_14131.randQty_inf_sup_left` in [`Properties.lean`](Papers/arxiv_2204_14131/Properties.lean) proves the distributive identity $X_{t \land (s \lor r)} = X_{(t \land s) \lor (t \land r)}$ as stated in Section 4 (`main.tex:953`).

## Source & Attribution

- **Title**: *Compound conditionals as random quantities and Boolean algebras*
- **Author(s)**: Tommaso Flaminio, Angelo Gilio, Lluis Godo, Giuseppe Sanfilippo
- **Copyright**: Copyright © 2022 Tommaso Flaminio, Angelo Gilio, Lluis Godo, Giuseppe Sanfilippo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14131 (`arXiv:2204.14131v2`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and proofs of Sections 2–6 and Appendices A1–A3 of `main.tex` (`arXiv:2204.14131v2`, lines 1–1692 up to `\end{document}`; commented and post-`\end{document}` draft material on lines 1693–1887 is excluded).

- **Axioms**: Every theorem and counterexample in `Papers/arxiv-2204.14131/` is proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and no external `megatheorem` axioms.
- **Namespace**: Every declaration sits inside `namespace Papers.arxiv_2204_14131`.
- **Canonical carriers**: Finite atomic Boolean algebras, free Boolean terms, quotient Boolean algebras, order ideals, and finitely additive probability measures are built directly on canonical shared carriers from `Mathlib` and `PaperLib` (`PaperLib.Order.BooleanAlgebra.{Atomic,FreeAtomless,Quotient,Probability}` and `PaperLib.Order.Semilattice.Congruence`).
- **Source discrepancies repaired**: Five minor typographical or quantifier-scope discrepancies in the compiled text of `main.tex` (Lemma 3.2, Example 3.9, Proposition 4.3, Example 5.5, and Appendix A2 Proposition 4.4(6)) are refuted verbatim under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean) and proved in their intended amended forms, so Theorem 4.5 and all downstream results in Sections 4–6 hold unconditionally for every finite nontrivial Boolean algebra. See `## Formalization Notes` for exact line citations and formal witnesses.

## Module Map

| Module | Source Scope | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv-2204.14131.lean`](Papers/arxiv_2204_14131/) | Root export module | Re-exports all 11 modules |
| [`Defs.lean`](Papers/arxiv_2204_14131/Defs.lean) | Section 3 & Appendix A1 | `Atom`, `NonBot`, `BasicCond`, `CondTerm`, `Models`, `atomEquivBoolHom`, `condSet`, `antecedentJoin`, `CondProb` |
| [`Reducts.lean`](Papers/arxiv_2204_14131/Reducts.lean) | Section 3 (Def 3.1, Lem 3.2, Ex 3.3) | `normCompl`, `normInf`, `normSup`, `normTerm`, `IsReduced`, `RedStep`, `reduct`, `card_condSet_reduct_lt`, `ex3_3_reducts` |
| [`Prevision.lean`](Papers/arxiv_2204_14131/Prevision.lean) | Sections 2.1–2.3 & 3 (Defs 3.4–3.5, Exs 3.6–3.9) | `condPrev`, `deFinetti_condPrev_eq`, `deFinetti_coherence_iff`, `condPrevTerm`, `randQty`, `bettingBalance_prevision_eq_zero`, `randQty_partition_sum`, `ex3_9_randQty` |
| [`AtomOrders.lean`](Papers/arxiv_2204_14131/AtomOrders.lean) | Combinatorial infrastructure | `AtomOrder`, `AtomPerm`, `remEvent`, `permWeight`, `sum_permWeight`, `evalLex`, `lexMinIdx` |
| [`PermExpansion.lean`](Papers/arxiv_2204_14131/PermExpansion.lean) | Sections 4–6 & Appendix A3 | `condPrevTerm_eq_sum_atomPerm`, `orderOmegaTerm`, `omegaTerm`, `condPrevTerm_orderOmegaTerm`, `randQty_eq_sum_omegaTerm` |
| [`LexCondProb.lean`](Papers/arxiv_2204_14131/LexCondProb.lean) | Semantic–lexicographic bridge | `lexCondProb`, `condPrevTerm_lexCondProb`, `equiv_iff_forall_evalLex` |
| [`Properties.lean`](Papers/arxiv_2204_14131/Properties.lean) | Section 4 & Appendix A2 | `randQty_eq_of_antecedentJoin_eq`, `replaceSubterm`, `randQty_replaceSubterm_eq_of_forall`, `randQty_inf_self`–`randQty_inf_sup_antecedent`, `CondRandAlgebra`, `CondRandAlgebra.evalLexOrderIso`, `CondRandAlgebra.mk_basicTerm_self`–`mk_basicTerm_sup_le` |
| [`Probability.lean`](Papers/arxiv_2204_14131/Probability.lean) | Section 5 (Def 5.1, Prop 5.2, Cors 5.3–5.4, Ex 5.5) | `termProb`, `termProb_determined_by_eval`, `termProb_inf_self`–`termProb_compl`, `condRandProbMeasure`, `condRandProbMeasure_basicTerm`, `ex5_5_termProb` |
| [`Comparison.lean`](Papers/arxiv_2204_14131/Comparison.lean) | Section 6 (Def 6.1, Thm 6.2, Cor 6.3) | `IsCondRelGen`, `condCongruenceIdeal`, `CondEventAlgebra`, `CondEventAlgebra.condFiberHom`, `condFiberOrderIsoTop`, `condRandOrderIsoCondEvent`, `isAtom_condRandAlgebra_iff`, `isAtom_condEventAlgebra_iff` |
| [`CanonicalProb.lean`](Papers/arxiv_2204_14131/CanonicalProb.lean) | Section 6 & Appendix A3 (Lem 6.4, Thm 6.5) | `termProb_omegaTerm_prod_pred`, `canonicalCondProbMeasure`, `canonicalCondProbMeasure_isStrictlyPositive`, `termProb_eq_canonicalCondProbMeasure`, `condRandProbMeasure_eq_comap_canonical`, `comparison_set_fin_two_witness`, `comparison_set_fin_three_witness` |
| [`Errata.lean`](Papers/arxiv_2204_14131/Errata.lean) | Verified source discrepancies | `errata_lemma_3_2_{compl,inf,sup}`, `errata_ex3_9`, `errata_prop_4_3_substi`, `errata_ex5_5`, `errata_appA2_prop_4_4_6` |

## Source-to-Lean Result Index

- **Section 2.1 (de Finetti conditional prevision & coherence, Eqs. `(1)`–`(4)`)**: `deFinetti_condPrev_eq`, `deFinetti_uncondPrev_eq`, `deFinetti_coherence_iff`, `randQty_basicTerm_eq_indicator` (`Prevision.lean`).
- **Sections 2.2–2.3 (conjunction of two conditionals, Eqs. `(5)`–`(6)`)**: `randQty_inf_basicTerm`, `randQty_inf_basicTerm_eq_indicator`, `condPrevTerm_inf_basicTerm`, `condPrevTerm_inf_basicTerm_div`, `randQty_inf_basicTerm_eq_cond_sum` (`Prevision.lean`).
- **Section 3 & Appendix A1**: `Atom`, `atomEquivBoolHom`, `CondTerm`, `CondProb` (`Defs.lean`); Definition 3.1 (`normTerm`, `RedStep`, `reduct`), amended Lemma 3.2 (`reduct_compl`, `reduct_inf`, `reduct_sup`), Example 3.3 (`ex3_3_reducts`, `ex3_3_redSet_subset`) (`Reducts.lean`); Definitions 3.4–3.5 (`condPrev`, `condPrevTerm`, `randQty`), Eq. `(7)` (`uncondPrev_randQty_eq_condPrevTerm`), betting balance remark (`bettingBalance_prevision_eq_zero`), partition decomposition (`randQty_partition_sum`), Examples 3.6–3.9 (`randQty_basicTerm`, `randQty_compl_basicTerm`, `randQty_inf_chain`, `randQty_inf_same_antecedent`, repaired `ex3_9_randQty`) (`Prevision.lean`).
- **Section 4 & Appendix A2**: Lemma 4.1 (`randQty_eq_of_antecedentJoin_eq`), Corollary 4.2 (`randQty_eq_of_reduct_eq`), amended Proposition 4.3 (`randQty_replaceSubterm_eq_of_forall`, `randQty_replaceSubterm_eq_of_reduct`, `randQty_replaceSubterm_eq_of_forall_reduct`), Proposition 4.4(1)–(9) (`randQty_inf_self`–`randQty_inf_sup_antecedent`), Theorem 4.5 (`CondRandAlgebra.instBooleanAlgebra`, `CondRandAlgebra.evalLexOrderIso`), Remark 4.6 (`CondRandAlgebra.le_iff_inf_eq`, `CondRandAlgebra.mk_le_mk_iff`), Proposition 4.7(i)–(vi) (`CondRandAlgebra.mk_basicTerm_self`–`CondRandAlgebra.mk_basicTerm_sup_le`) (`Properties.lean`).
- **Section 5**: Definition 5.1 (`termProb`), Proposition 5.2 (`termProb_determined_by_eval`), Corollary 5.3(1)–(10) (`termProb_inf_self`–`termProb_compl`), Corollary 5.4 (`condRandProbMeasure`, `condRandProbMeasure_basicTerm`), repaired Example 5.5 (`ex5_5_termProb`) (`Probability.lean`).
- **Section 6 & Appendix A3**: Definition 6.1 & requirements `(R1)`–`(R4)` / `(C1)`–`(C5)` (`CondEventAlgebra`, `condFiberHom`, `condFiberOrderIsoTop`, `CondEventAlgebra.lift`), Theorem 6.2 (`isAtom_condRandAlgebra_iff`, `isAtom_condEventAlgebra_iff`), Corollary 6.3 (`condRandOrderIsoCondEvent`, `condEventOrderIsoCondRand`) (`Comparison.lean`); Lemma 6.4 (`termProb_orderOmegaTerm`, `termProb_omegaTerm`, `termProb_omegaTerm_prod_pred`), Theorem 6.5 (`canonicalCondProbMeasure`, `canonicalCondProbMeasure_isStrictlyPositive`, `termProb_eq_canonicalCondProbMeasure`, `condRandProbMeasure_eq_comap_canonical`), and explicit nontrivial domain witnesses (`comparison_set_fin_two_witness`, `comparison_set_fin_three_witness`) (`CanonicalProb.lean`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_14131'
lake exe axioms --module 'Papers.arxiv_2204_14131'
```
