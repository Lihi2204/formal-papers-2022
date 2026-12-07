# A Reunion of Gödel, Tarski, Carnap, and Rosser

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saeed Salehi**, *A Reunion of Gödel, Tarski, Carnap, and Rosser*,
`arXiv:2210.04502v2`.

## Source & Attribution

- **Title**: *A Reunion of Gödel, Tarski, Carnap, and Rosser* (`A Reunion of Godel, Tarski, Carnap, and Rosser`)
- **Author(s)**: Saeed Salehi
- **Copyright**: Copyright © 2022 Saeed Salehi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04502 (`arXiv:2210.04502v2`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems of `main.tex`
(`arXiv:2210.04502v2`, Sections 1–4) are formalized inside `namespace Papers.arxiv_2210_04502`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorem axioms or conditional conjecture hypotheses. In particular, Presburger's theorem (used
in Section 2 to establish decidability of $T^* = \mathrm{Th}(\mathfrak{M}^*)$ and computability of
the parity-modified Ackermann coding $\llcorner \cdot \lrcorner$) is proved from scratch under
standard Lean axioms in `PaperLib.ModelTheory.Arithmetic.PresburgerDecidability` (via
`PaperLib.ModelTheory.Arithmetic.PresburgerQE`).

See `README.md#formalization-notes` for two boundary notes regarding the empty syntactic string $\eta = []$ in
Ackermann's negation-shift formula and the post- remark;
because every $\mathcal{L}^*$-sentence is nonempty, all sentence-level lemmas and main theorems
hold as stated.

## Module Map

### Paper Modules (`Papers/arxiv_2210_04502/`)

- `Papers/arxiv_2210_04502/Coding.lean`: Polish
  prefix token serialization (`SyntaxSym`, `exprTerm`, `exprFormula`, `exprSentence`,
  `exprFormula1`, `exprFormula2`), abstract computable injective Gödel codings (`GodelCoding`),
  the language $\mathcal{L}^* = \{0, 1, <, +, \nu\}$ (`LStar`), compatible structures
  (`CompatibleLStar`), and the base theory $Q^-$ (`QMinus`, `nat_models_qMinus`).
- `Papers/arxiv_2210_04502/Unification.lean`: syntactic consistency and
  completeness, the four syntactic principles `GodelProp`, `TarskiProp`, `CarnapProp`, and
  `RosserProp`, the cyclic implications $(1 \Rightarrow 2 \Rightarrow 3 \Rightarrow 4 \Rightarrow
  1)$, `unification_tfae` over any $T \supseteq Q^-$, and `semantic_diagonal_of_carnapProp`.
- `Papers/arxiv_2210_04502/AckermannCoding.lean`:
  Ackermann's (1937) prefix coding `ackermannCode` (`ackermannCoding`), odd symbol codes with
  $\neg \mapsto 3$, injectivity, primitive recursiveness, non-surjectivity at $0$ and $4$, the
  nonempty negation-shift identity `ackermannCode_neg_cons`, and the empty-string counterexample
  `ackermannCode_neg_singleton_ne`.
- `Papers/arxiv_2210_04502/Countermodel.lean`: piecewise linear $\nu^*$, the structure $\mathfrak{M}^*$ on $\mathbb{N}$ and
  its complete theory $T^*$ (`TStar`), decidability `tStar_isDecidable` via $\{1, +\}$-elimination
  of $\nu^*$ to ordered Presburger arithmetic, the parity-modified Ackermann coding `newCoding`,
  sentence negation `nuStar_codeSentence`, non-sentence behavior (`nuStar_newCode_ne_of_not_sentence`,
  `nuStar_newCode_add_one_of_ne_nil_of_not_sentence`, `nuStar_newCode_nil_ne`), $Q^- \subseteq T^*$
  (`qMinus_subset_tStar`), and the joint refutation `tStar_countermodel_theorem` of all four
  principles on $T^*$.
- `Papers/arxiv_2210_04502/ChaitinDiagonal.lean`: Chaitin-style complexity proofs over strict Robinson arithmetic
  $\mathsf{Q}_<$ (`FirstOrder.StrictArithmetic.robinsonQLt` in
  `FirstOrder.Language.strictArithmetic`) using single-oracle programs
  (`TauCeti.Oracle.Single.Code`), Rosser-guarded oracle stage evaluation (`chaitinCompFormula`),
  semantic oracle complexity `kolmogorovChaitinComplexity` (and its oracle uncomputability
  `not_recursiveIn_kolmogorovChaitinComplexity` alongside `recursiveIn_min_chaitinSentence`),
  Kleene's oracle recursion theorem (`chaitinFixedPointIndex`), Gödel–Tarski's Truth-Undefinability
  Theorem (`tarski_undefinability_chaitin`), and the Weak Syntactic Gödel–Carnap Diagonal Lemma
  (`provable_chaitin_weak_diagonal`, `weak_diagonal_lemma_chaitin`).
- `Papers/arxiv_2210_04502/ConstructiveDiagonal.lean`:
  constructive proof of the Strong Syntactic Gödel–Carnap Diagonal Lemma over $\mathsf{Q}_<$
  building the Rosser-guarded partial diagonal representation $\boldsymbol{\sigma}(x, y)$
  (`constructiveDiagFormula`), the auxiliary formulas $\zeta, \tau, \kappa$, computable extractors
  `constructiveDiagonalFromExpr` and `constructiveDiagonalFromCode` (plus partial recursive
  `constructiveDiagonalPartrec` on arbitrary Gödel codes), and fixed-point provability
  `constructiveDiagonal_provable` (`strong_syntactic_diagonal_lemma`).

### Reusable Prerequisite Modules (`PaperLib/ModelTheory/Decidability/`)

- `PaperLib.ModelTheory.Decidability.StrictArithmetic`: strict Presburger arithmetic
  `(0, 1, +, <)` (and its decidability over $\mathbb{N}$) and strict Robinson arithmetic
  $\mathsf{Q}_<$ in `(0, 1, +, *, <)` with numeral arithmetic, $\Delta_0$-absoluteness, and
  $\Sigma_1$-completeness.
- `PaperLib.ModelTheory.Decidability.RosserGuard`: existential $\Delta_0$-normal form for
  ordered $\Sigma_1$-formulas over $\mathbb{N}$ and Rosser-guarded single-valued functional and
  strong predicate representability across all models of $\mathsf{Q}_<$.

## Formalization Notes

Statement discrepancies noted while formalizing Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap,
and Rosser*, `arXiv:2210.04502v2` (`main.tex`).

1. **Empty-string boundary in Lemma 2.5 (, `main.tex` lines 377–396)**:
   Definition 2.4 (, `main.tex` lines 364–372) specifies that $0$ is not the
   code of any expression, $1$ is the code of the empty string, $\neg$ has symbol code $3$, and a
   nonempty string $\langle a_1, \dots, a_\ell \rangle$ has code
   $\sum_{k=1}^\ell 2^{\sum_{j=1}^k (a_j + 1)}$. Lemma 2.5 states that
   $\llceil \neg \eta \rrceil = 16(1 + \llceil \eta \rrceil)$ holds for *every* string $\eta$. At
   the empty string $\eta = []$, Definition 2.4 gives $\llceil [] \rrceil = 1$ rather than the
   empty sum $0$, so $\llceil \langle \neg \rangle \rrceil = 2^{3 + 1} = 16$ while
   $16(1 + \llceil [] \rrceil) = 16(1 + 1) = 32$.
   - **Counterexample**: `Papers.arxiv_2210_04502.ackermannCode_neg_singleton_ne`
     (`Papers/arxiv_2210_04502/AckermannCoding.lean`).
   - **Repair**: `Papers.arxiv_2210_04502.ackermannCode_neg_cons` proves
     `ackermannCode (.neg :: η) = 16 * (1 + ackermannCode η)` for every nonempty string `η ≠ []`.
     Because every serialized $\mathcal{L}^*$-sentence is nonempty (`exprSentence_ne_nil`),
     Lemma 2.7 (, `nuStar_codeSentence`) and Theorem 2.8 (,
     `tStar_countermodel_theorem`) are unaffected and hold unconditionally.

2. **Empty-string boundary in the post-Lemma 2.7 non-sentence remark (`main.tex` lines 470–471)**:
   Immediately after Lemma 2.7, the text remarks that if $\eta$ is not a sentence, then Lemma 2.7
   fails and indeed $\nu^*(\llcorner \eta \lrcorner) + 1 = \llcorner \neg \eta \lrcorner$. Because
   that quantitative identity relies on Lemma 2.5, the empty string $\eta = []$ (which is not a
   sentence) gives $\llcorner [] \lrcorner = 1 + 2 \cdot 1 = 3$ and
   $\nu^*(\llcorner [] \lrcorner) + 1 = (16 + 16 \cdot 3) + 1 = 65$, whereas
   $\llcorner \langle \neg \rangle \lrcorner = 1 + 2 \cdot 16 = 33$.
   - **Counterexample**: `Papers.arxiv_2210_04502.nuStar_newCode_nil_ne`
     (`Papers/arxiv_2210_04502/Countermodel.lean`).
   - **Repair**: Inequality $\nu^*(\llcorner \eta \lrcorner) \ne \llcorner \neg \eta \lrcorner$
     holds for *every* non-sentence expression $\eta$ including `[]`
     (`Papers.arxiv_2210_04502.nuStar_newCode_ne_of_not_sentence`), and the shift identity
     $\nu^*(\llcorner \eta \lrcorner) + 1 = \llcorner \neg \eta \lrcorner$ holds for every nonempty
     non-sentence expression $\eta \ne []$
     (`Papers.arxiv_2210_04502.nuStar_newCode_add_one_of_ne_nil_of_not_sentence`).
