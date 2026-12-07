# Relational Models for the Lambek Calculus with Intersection and Constants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with
Intersection and Constants* (`arXiv:2210.00654v1`, Logical Methods in Computer Science 19(4:32),
2023).

All declarations, definitions, lemmas, counterexamples, and theorems live inside
`namespace Papers.arxiv_2210_00654` and are proved **entirely under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms, zero `sorry`s, and zero
conjecture hypotheses. Cited classical background theorems (Andréka–Mikulás 1994 strong
completeness of $\mathbf{L}\wedge$ and $\mathbf{L}^\Lambda$, and Mikulás 2015 weak completeness of
$\mathbf{L}^\Lambda\wedge$) are also proved directly from first principles. Four statement
discrepancies discovered in the compiled LaTeX source (`Rmod_unit_jour.tex`, `arXiv:2210.00654v1`)
are formally refuted and sharply repaired under [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Relational Models for the Lambek Calculus with Intersection and Constants*
- **Author(s)**: Stepan L. Kuznetsov
- **Copyright**: Copyright © 2022 Stepan L. Kuznetsov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00654 (`arXiv:2210.00654v1`); DOI: https://doi.org/10.46298/lmcs-19(4:32)2023; Logical Methods in Computer Science, Volume 19, Issue 4 (December 18, 2023) lmcs:10120
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root entry point: [`Papers/arxiv_2210_00654.lean`](Papers/arxiv_2210_00654/) (`Papers.arxiv_2210_00654`).

| Module | Contents |
| :--- | :--- |
| `Syntax.lean` | Formula languages (`Formula`, `ConstFreeFormula`, `LambekFormula`, `ProdFreeFormula`, `ProdConstFreeFormula`), embeddings, substitution, sequents, and currying. |
| `Calculi.lean` | Gentzen calculi (`LEwuzDeriv`, `LEwuzCutFree`, `LEwDeriv`, `LLwDeriv`, `LEDeriv`, `LLDeriv`, `LEDwuzDeriv`, `LEDwDeriv`), compactness, substitution, and Lambek non-emptiness invariants. |
| `Semantics.lean` | Relativized and square relational operations (`relLdiv`, `relRdiv`, `sqLdiv`, `sqRdiv`), `RModel`, `SquareRModel`, strong soundness, and non-conservativity of $\mathbf{L}^\Lambda$ over $\mathbf{L}$ (`(p \backslash p) \backslash q \to q`). |
| `CutElimination.lean` | Cut admissibility and cut elimination for pure $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, failure of cut elimination from hypotheses, and pure conservativity of elementary fragments. |
| `ClassicalCompletenessLLwGraph.lean` | Transfinite labelled graph construction for $\mathbf{L}\wedge$ (`LLwCanonGraph`, `exists_llwCanonGraph`). |
| `ClassicalCompletenessLLw.lean` | Andréka–Mikulás (1994) strong completeness of $\mathbf{L}\wedge$ w.r.t. all relativized R-models (Theorem 1.8). |
| `ClassicalCompletenessLE.lean` | Andréka–Mikulás (1994) strong completeness of $\mathbf{L}^\Lambda$ w.r.t. square R-models via labelled multigraphs (Theorem 1.9). |
| `StdConstantModels.lean` | Standard $\mathbf{0}/\mathbf{1}$ interpretations (`IsStdZero`, `IsStdOne`) and weak-completeness counterexamples (Proposition 2.1, Buszkowski 2006, Andréka–Mikulás 2011). |
| `NonstandardConstants.lean` | Closed relation families (`IsRelClosed`), $\mathcal{A}$-units and $\mathcal{A}$-zeros, Section 2 example refutation and `monotoneRelFamily` repair, Lemmas 2.3–2.4, `NonstdSquareRModel`, strong soundness (Prop. 2.6), and $\mathbb{Q}$ non-vacuity witness. |
| `GraphConstruction.lean` | Transfinite labelled graph engine (`GraphSystem`, `FiniteRelGraph`), Lemmas 3.2 and 7.5 refutations (`LiteralGraph`, `LiteralGraphH`), and finite-set-relativized constructions (`exists_finiteRelGraph_withCdot2`, `exists_finiteRelGraph_noCdot2`). |
| `WeakCompleteness.lean` | Universal model $\mathcal{M}_0^{\mathcal{A}}$, weak completeness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (Theorem 3.1), constant-free reduct (Remark 3.4), and Mikulás' Theorem 1.10. |
| `StrongCounterexample.lean` | Auxiliary calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$, cut elimination, and Theorem 4.1 counterexample refuting strong completeness of $\mathbf{L}^\Lambda\wedge$ and $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. |
| `IterativeDivisionCutElim.lean` | Syntax, infinitary $\omega$-calculi $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$, cut elimination, pure conservativity, and `itDGraphSystem`. |
| `IterativeDivision.lean` | Reflexive-transitive closure `relStar`, `ItDNonstdSquareRModel`, `ItDSquareRModel`, strong soundness, $\mathbb{Q}$ witness, and weak completeness (Theorem 5.1 and constant-free reduct). |
| `IterativeDivisionCounterexample.lean` | Auxiliary calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$, cut elimination, and failure of strong completeness for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. |
| `ExponentialConservativity.lean` | Exponential syntax `BangFormula`, calculi `BangLEwuzDeriv` and `RelBangLEwuzDeriv`, and cut elimination for pure $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. |
| `StrongConservativity.lean` | Modalized deduction theorem (Lemma 6.2), Remark 6.3 refutation and `InterRFreeLEwuzDeriv` repair, and strong conservativity (Theorem 6.1). |
| `ProductFreeStrongCompleteness.lean` | Product-free closed families (`IsProdFreeRelClosed`), Lemma 7.1, Corollary 7.2, Proposition 7.3, $\mathbb{Z} \times \mathbb{Z}$ counterexample (`0 \to 0 \cdot r`), and strong completeness (Theorems 7.4 and 7.6). |

## Source-to-Lean Result Index

All identifiers below are in `namespace Papers.arxiv_2210_00654`.

| Paper item (`Rmod_unit_jour.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Sec. 1 (L231–236): cut elim. & pure conservativity | `LEwuzDeriv.toCutFree`, `LEwDeriv.empty_iff_lewuzDeriv_empty`, `LEDeriv.empty_iff_lewuzDeriv_empty`, `LEDwuzDeriv.empty_iff_lewuzDeriv_empty`, `LEDwDeriv.empty_iff_lewuzDeriv_empty`, `not_cutElimination_hyp` | Pure cut elimination, failure from hypotheses, and subformula-property conservativity |
| Sec. 1 (L239): $\mathbf{L}^\Lambda$ non-conservative over $\mathbf{L}$ | `leDeriv_ldiv_self_ldiv`, `lewDeriv_ldiv_self_ldiv`, `not_llDeriv_ldiv_self_ldiv`, `not_llwDeriv_ldiv_self_ldiv` | $(p \backslash p) \backslash q \to q$ |
| Defs. 1.1–1.7 (`Df:Rmod`, `Df:truth`) | `RModel`, `SquareRModel`, `RModel.SatisfiesSequent`, `SquareRModel.SatisfiesSequent`, `SemanticallyEntails`, `IsStronglySound`, `IsStronglyComplete` | Also strong soundness `llw_isStronglySound`, `ll_isStronglySound`, `lew_isStronglySound`, `le_isStronglySound`, `ledw_isStronglySound` |
| Theorem 1.8 (`Th:AndrekaMikulas`) | `llw_isStronglyComplete`, `llw_isStronglyComplete_univ`, `llw_isStronglyComplete_ulift`, `llw_entails_iff_deriv` | Proved directly via `LLwCanonGraph` |
| Theorem 1.9 (`Th:AndrekaMikulasLE`) | `le_isStronglyComplete`, `LEDeriv.complete` | Proved directly via labelled multigraphs |
| Theorem 1.10 (`Th:Mikulas`) & Remark 3.4 | `lew_isWeaklyComplete`, `lewDeriv_of_forall_squareRModel`, `universalModel_toSquareRModel_satisfies_iff` | Derived via constant-free reduct of $\mathcal{M}_0^{\mathcal{A}}$ |
| Sec. 2 Proposition 2.1 (L322–364) | `prop_2_1`, `prop2_1Sequent_satisfied`, `not_lewuzDeriv_prop2_1Sequent` | Standard $\mathbf{0}$ counterexample (`p ≠ q`) |
| Sec. 2 (L369–378): AM11 & Buszkowski 2006 | `buszkowski_counterexample`, `andrekaMikulas_counterexample`, `andrekaMikulas_contraction_counterexample` | Standard $\mathbf{1}$ counterexamples |
| Definition 2.2 (`Df:Aunit`) & L397 example | `IsRelClosed`, `IsFamilyUnit`, `IsFamilyZero`, `isFamilyUnit_unique`, `isFamilyZero_unique`, `not_isRelClosed_naiveFamily`, `monotoneRelFamily` | See Formalization Notes §1 for refutation and sharp repair |
| Lemma 2.3 (`Lm:zerozero`) | `familyZero_comp_eq`, `comp_familyZero_eq` | Zero absorption in $\mathcal{A}$ |
| Lemma 2.4 (`Lm:deltaunit`) | `sqRdiv_familyUnit`, `sqLdiv_familyUnit`, `familyUnit_subset_iff_id_subset`, `id_subset_familyUnit` | $U_{\mathcal{A}} \subseteq R \iff \delta \subseteq R$ |
| Definition 2.5 (`Df:RmodNS`) & Prop. 2.6 | `NonstdSquareRModel`, `LEwuzDeriv.sound`, `lewuz_isStronglySound`, `exists_nonstdSquareRModel_nontrivial` | Includes nontrivial $\mathbb{Q}$ witness |
| Theorem 3.1 (`Th:weak`) & Lemma 3.2 (`Lm:graph`) | `lewuz_isWeaklyComplete`, `universalModel`, `universalModel_satisfies_iff`, `FiniteRelGraph`, `exists_finiteRelGraph_withCdot2`, `not_nonempty_literalGraph` | See Formalization Notes §2 for literal `Lm:graph` refutation & repair |
| Theorem 4.1 (`Th:counterexample`) | `thm_4_1_counterexample`, `not_lewIsStronglyComplete`, `not_nonstdLEwuzIsStronglyComplete`, `LEwuzbcDeriv.toCutFree` | Requires pairwise distinct $a, b, c, d$ |
| Sec. 5 Theorem 5.1 (L851–879) & reduct | `LEwuzItDDeriv.toCutFree`, `lewuzItD_isStronglySound`, `lewuzItD_isWeaklyComplete`, `lewItD_isWeaklyComplete`, `exists_itDNonstdSquareRModel_nontrivial` | Also strong incompleteness `not_nonstdLEwuzItDIsStronglyComplete`, `not_lewItDIsStronglyComplete` (L848–849) |
| Sec. 6 (L923): cut elim. for $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ | `BangLEwuzDeriv.toCutFree`, `BangLEwuzCutFree.cut` | Pure cut elimination |
| Lemma 6.2 (`Lm:ded`) & Remark 6.3 | `lewuzDeriv_to_bangLEwuzDeriv`, `ded_backward_prodFree`, `ded_backward_prodConstFree`, `not_relBangLEwuzDeriv_inter_var`, `InterRFreeLEwuzDeriv.to_relBangLEwuzDeriv` | See Formalization Notes §4 for Remark 6.3 refutation & repair |
| Theorem 6.1 (`Th:strongconserv`) | `ledwuzDeriv_iff_lewuzDeriv`, `ledwDeriv_iff_lewuzDeriv` | Strong conservativity for product-free fragments |
| Lemma 7.1, Cor. 7.2, Prop. 7.3, L1009 | `familyZero_comp_subset`, `comp_familyZero_subset`, `evalAntecedentSquare_mem_zero_subset`, `ledwuz_isStronglySound`, `not_lewuz_weaklySound_on_prodFreeNonstd` | Includes $\mathbb{Z} \times \mathbb{Z}$ witness for $\mathbf{0} \not\to \mathbf{0} \cdot r$ |
| Theorem 7.4 (`Th:strong`), Lemma 7.5 (`Lm:graphH`) | `ledwuz_isStronglyComplete`, `hUnivModel`, `exists_finiteRelGraph_noCdot2`, `not_nonempty_literalGraphH` | See Formalization Notes §3 for literal `Lm:graphH` refutation & repair |
| Theorem 7.6 (L1080–1086) | `ledw_isStronglyComplete`, `ledw_entails_iff_deriv` | Strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ w.r.t. square R-models |

## Formalization Notes

This section records verified statement discrepancies between the compiled LaTeX source
(`Rmod_unit_jour.tex`, `arXiv:2210.00654v1`, LMCS 19(4:32), 2023)
and the formal proofs in `Papers/arxiv_2210_00654/`. Every discrepancy below is accompanied by a
formal counterexample theorem and a sharp repair proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Example of a Non-Diagonal $\mathcal{A}$-Unit (`Rmod_unit_jour.tex:397`, `arXiv:2210.00654v1`)

- **Compiled statement**: Immediately after Definition 2.2 (`Df:Aunit`), the paper proposes an
  example of a closed relation family on $W' = W \times \{1, 2\}$ (for non-empty $W$) by defining
  $R'$ via $(x, i) R' (y, j) \iff xRy \wedge i \le j$ and setting
  $\mathcal{A} = \{ R' \mid R \subseteq W \times W \}$.
- **Discrepancy**: For any non-empty set $W$, this family $\mathcal{A}$ is not closed under left
  or right relational division ($\backslash$, $/$), because $\varnothing' = \varnothing$ yields
  $\varnothing' \backslash \varnothing' = \varnothing' / \varnothing' = W' \times W' \notin \mathcal{A}$
  (every $R'$ excludes pairs $((x, 1), (y, 0))$).
- **Formal refutation**:
  - `Papers.arxiv_2210_00654.sqLdiv_naiveLiftRel_empty_not_mem`
  - `Papers.arxiv_2210_00654.sqRdiv_naiveLiftRel_empty_not_mem`
  - `Papers.arxiv_2210_00654.not_isRelClosed_naiveFamily`
- **Sharp repair**: Replace $\mathcal{A}$ with the family `Papers.arxiv_2210_00654.monotoneRelFamily W`
  of all relations on $W \times \mathrm{Fin}\,2$ that are antitone in the first $\mathrm{Fin}\,2$
  coordinate and monotone in the second. Every lifted relation $R'$ lies in this family
  (`naiveFamily_subset_monotoneRelFamily`), the family is closed under $\circ$, $\backslash$, $/$,
  and $\cap$ (`isRelClosed_monotoneRelFamily`), and $\delta' = \mathrm{deltaLift}\, W$ is its
  $\mathcal{A}$-unit with $\delta' \neq \delta$ (`isFamilyUnit_monotoneRelFamily`,
  `deltaLift_ne_id`), while $\varnothing$ is its $\mathcal{A}$-zero (`isFamilyZero_monotoneRelFamily`).
- **Typographical note (`Df:RmodNS`, `Rmod_unit_jour.tex:428`)**: The text reads
  "$\mathbf{0}_{\mathfrak{A}}$ is the $\mathfrak{A}$-unit" where
  "$\mathbf{0}_{\mathfrak{A}}$ is the $\mathfrak{A}$-zero" is meant; the formalization uses
  `IsFamilyZero family zeroRel` in `Papers.arxiv_2210_00654.NonstdSquareRModel`.

### 2. Unrelativized `Aprev` / `Asucc` Quantifiers in `Lm:graph` (`Rmod_unit_jour.tex:465-480`, `arXiv:2210.00654v1`)

- **Compiled statement**: Lemma 3.2 states items 6 (`It:Aprev`) and 7
  (`It:Asucc`) with universal quantification over all vertices $z \in V$ (resp. $x \in V$) after
  choosing the witness vertex $x \in V$ (resp. $z \in V$):
  - for all $y \in V$ and $A$, there exists $x \in V$ such that for all $z \in V$, if $(y, z) \in E$,
    then $\ell(x, z) = A \cdot \ell(y, z)$;
  - for all $y \in V$ and $A$, there exists $z \in V$ such that for all $x \in V$, if $(x, y) \in E$,
    then $\ell(x, z) = \ell(x, y) \cdot A$.
- **Discrepancy**: Because `Aprev` and `Asucc` are stated over all $z \in V$ (resp. $x \in V$)
  globally rather than over finite subsets of $V$, applying `Aprev` to $(y, \mathbf{0})$ (giving $x$)
  and `Asucc` to $(y, \mathbf{0})$ (giving $z$) forces $\ell(x, z)$ to equal both
  $\mathbf{0} \cdot (\ell(y, y) \cdot \mathbf{0})$ and $(\mathbf{0} \cdot \ell(y, y)) \cdot \mathbf{0}$,
  contradicting syntactic non-associativity of the formula product constructor `Formula.mul`.
  Additionally, the universal-model division proof (`Rmod_unit_jour.tex:518`) invokes
  $(x, z) \in E \implies (y, z) \in E$ for a vertex $x$ added at stage $3i$, which holds for
  vertices $z$ already present at stage $3i$ (or in a given finite set) rather than arbitrary later
  vertices $z$.
- **Formal refutation**:
  - `Papers.arxiv_2210_00654.not_nonempty_literalGraph`
  - `Papers.arxiv_2210_00654.not_exists_literalGraph_empty`
  - `Papers.arxiv_2210_00654.not_exists_total_literalGraphH` (even with totalized labelling
    functions)
- **Sharp repair**: `Papers.arxiv_2210_00654.FiniteRelGraph` relativizes `Aprev` and `Asucc`
  to any finite vertex subset $T : \mathrm{Finset}\, V$ and pairs each with edge-equivalence
  $((x, z) \in E \leftrightarrow (y, z) \in E)$ for $z \in T$ (resp.
  $(x, z) \in E \leftrightarrow (x, y) \in E$ for $x \in T$). This matches the stagewise
  construction in the proof (`Rmod_unit_jour.tex:580-582, 621`), is constructed unconditionally
  in `Papers.arxiv_2210_00654.exists_finiteRelGraph_withCdot2`, and suffices for all downstream
  proofs of Theorems 3.1 (`Th:weak`), 1.10 (`Th:Mikulas`), and 5.1.

### 3. Unrelativized `Aprev` / `Asucc` Quantifiers in `Lm:graphH` (`Rmod_unit_jour.tex:1023-1037`, `arXiv:2210.00654v1`)

- **Compiled statement**: Lemma 7.5 repeats items 6 and 7 of Lemma 3.2 (as
  items 5 and 6) with the same global unrelativized quantifiers over all $z \in V$ (resp. $x \in V$).
- **Discrepancy**: The same contradiction with `Formula.mul` non-associativity refutes any nonempty
  literal graph satisfying Lemma 7.5.
- **Formal refutation**:
  - `Papers.arxiv_2210_00654.not_nonempty_literalGraphH`
  - `Papers.arxiv_2210_00654.not_exists_literalGraphH`
  - `Papers.arxiv_2210_00654.not_exists_total_literalGraphH`
- **Sharp repair**: `Papers.arxiv_2210_00654.exists_finiteRelGraph_noCdot2` constructs the
  finite-set-relativized `FiniteRelGraph` for any `GraphSystem` (used with `formulaGraphSystem α H`
  in Theorem 7.4 `Papers.arxiv_2210_00654.ledwuz_isStronglyComplete` and Theorem 7.6
  `Papers.arxiv_2210_00654.ledw_isStronglyComplete`).

### 4. Weakening-Free Relevant Exponential Modality in Remark 6.3 (`Rmod_unit_jour.tex:963-965`, `arXiv:2210.00654v1`)

- **Compiled statement**: Remark 6.3 asserts that the exponential weakening rule ${!}W$ was never
  used in the proof of Lemma 6.2 (`Lm:ded`, item 1) and therefore may be dropped, replacing the
  full exponential modality with the relevant modality.
- **Discrepancy**: While ${!}W$ is unused in the other rules, the two-premise intersection rule
  $\wedge R$ (`interR`) requires identical antecedent multisets in both premises. In the presence of
  hypotheses $\mathcal{H} = \{ \Lambda \to p, \Lambda \to q \}$ ($p \neq q$), $\Lambda \to p \wedge q$
  follows from $\mathcal{H}$ in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, yet no finite list
  $L$ of formulas from $\{p, q\}$ yields a derivation of ${!}L \to p \wedge q$ in the
  weakening-free relevant exponential calculus (`RelBangLEwuzDeriv ∅`), because without ${!}W$
  every hypothesis formula present in $!L$ contributes to both branches of $\wedge R$.
- **Formal refutation**:
  - `Papers.arxiv_2210_00654.lewuzDeriv_inter_var_example`
  - `Papers.arxiv_2210_00654.not_relBangLEwuzDeriv_inter_var` (proved via soundness in a
    4-element commutative idempotent quantale over $\mathcal{P}(\mathrm{Bool} \times \mathrm{Bool})$)
- **Sharp repair**: Omitting $\wedge R$ (`Papers.arxiv_2210_00654.InterRFreeLEwuzDeriv`) yields
  a valid weakening-free relevant modalized deduction theorem
  (`Papers.arxiv_2210_00654.InterRFreeLEwuzDeriv.to_relBangLEwuzDeriv`), which in particular holds
  for the intersection-free Lambek calculus `LEDeriv`
  (`Papers.arxiv_2210_00654.LEDeriv.to_relBangLEwuzDeriv`). Meanwhile, Theorem 6.1 (`Th:strongconserv`)
  for $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ and
  $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ remains completely valid using full `BangLEwuzDeriv`
  with ${!}W$ (`ledwuzDeriv_iff_lewuzDeriv`, `ledwDeriv_iff_lewuzDeriv`).
