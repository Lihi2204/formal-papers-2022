# Logic of Combinatory Logic (`arXiv:2212.06675`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Logic of Combinatory Logic* by Simona Kašterović and Silvia Ghilezan
(`arXiv:2212.06675v1`), built under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All paper declarations live strictly inside `namespace Papers.arxiv_2212_06675`.

## Formalization Notes

This section records three statement discrepancies identified while formalizing
`main_arxiv.tex` (`arXiv:2212.06675`, *Logic of Combinatory
Logic* by Simona Kašterović and Silvia Ghilezan), together with the corresponding Lean 4
counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean) and the sharp repaired
statements proved in [`Syntax.lean`](Papers/arxiv_2212_06675/Syntax.lean), [`Equational.lean`](Papers/arxiv_2212_06675/Equational.lean),
[`LCLSyntax.lean`](Papers/arxiv_2212_06675/LCLSyntax.lean), and [`Completeness.lean`](Papers/arxiv_2212_06675/Completeness.lean).

### 1. Conservativity Target in Theorem 5.19

- **Source location**: `main_arxiv.tex` (`arXiv:2212.06675`),
  Section 5.3, Theorem 5.19 (lines 1087–1092).
- **Note**: The statement and final line of the proof write $\Gamma \vdash_{\mathrm{CL}} M : \sigma$
  (derivability in the unextended system $CL_\rightarrow$ of Figure 2), even though the proof
  appeals directly to Theorem 5.18, whose conclusion is
  $\Gamma \vdash_{\mathrm{CL}^=} M : \sigma$ (derivability in the $\mathcal{EQ}^\eta$-extended
  system $CL_\rightarrow^=$). As the paper itself shows just above Theorem 5.14 (line 1020),
  for distinct variables $x \neq y$ and any simple type $\sigma$,
  $\{x : \sigma\} \models \mathsf{K} x y : \sigma$ holds whereas
  $\{x : \sigma\} \nvdash_{\mathrm{CL}} \mathsf{K} x y : \sigma$. Because $\mathsf{K} x y : \sigma$
  is typable (e.g. from $\{x : \sigma, y : \sigma\}$) and $x =_{w,\eta} \mathsf{K} x y$, axiom
  `(Ax 5)` and `(MP)` directly yield $\{x : \sigma\} \vdash \mathsf{K} x y : \sigma$ in $LCL$.
  Hence $LCL$ is a conservative extension of $CL_\rightarrow^=$, not of $CL_\rightarrow$.
  (In the same proof, line 1091 also cites Theorem 5.11 where Theorem 5.1
  is the direction $\Gamma \vdash M : \sigma \implies \Gamma \models M : \sigma$.)
- **Machine-checked counterexample**:
  `Papers.arxiv_2212_06675.counterexample_conservative_extension_cl` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean), showing that for $\Gamma = \{x_0 : a_0\}$,
  $M = \mathsf{K} x_0 x_1$, and $\sigma = a_0$, the statement $M : \sigma$ is typable in
  $CL_\rightarrow$ and derivable from $\Gamma$ in $LCL$, yet $\Gamma \nvdash_{\mathrm{CL}} M : \sigma$.
- **Formalized statement**: `Papers.arxiv_2212_06675.conservative_extension_clEq` and
  `Papers.arxiv_2212_06675.conservative_extension_clEq_iff` in
  [`Completeness.lean`](Papers/arxiv_2212_06675/Completeness.lean): for every basis $\Gamma$, term $M$, and simple type
  $\sigma$, $\Gamma \vdash M : \sigma \iff \Gamma \vdash_{\mathrm{CL}^=} M : \sigma$.

### 2. Typability Side-Condition on Atomic Statements vs. Application and Equational Closure

- **Source location**: `main_arxiv.tex` (`arXiv:2212.06675`),
  Section 3.1 (line 423), Figure 3 `(Ax 4)` and `(Ax 5)` (lines 453–454), Lemma 5.7
  (lines 933 and 937), and Theorem 5.18 (line 1078).
- **Note**: Section 3.1 restricts atomic formulas $M : \sigma$ of $LCL$ to the subset
  $CL_\rightarrow$ of statements typable in simple types from some basis, and Figure 3 repeats
  this side-condition on `(Ax 4)` and `(Ax 5)`. However:
  1. Typability in $CL_\rightarrow$ is not preserved under $\mathcal{EQ}^\eta$-provable equality:
     the self-application combinator $\mathsf{S}\mathsf{I}\mathsf{I}$ has no simple type, so for
     any variable $x$ and type $\sigma$, the term $N = \mathsf{K} x (\mathsf{S}\mathsf{I}\mathsf{I})$
     satisfies $x = N$ in $\mathcal{EQ}^\eta$, $\{x : \sigma\} \models N : \sigma$, and
     $\{x : \sigma\} \vdash_{\mathrm{CL}^=} N : \sigma$, while $N : \sigma \notin CL_\rightarrow$.
     Under the restricted syntax, $N : \sigma$ is not a well-formed formula, so `(Ax 5)` cannot
     enforce $\mathcal{EQ}^\eta$-invariance of $A^\sigma = \{[M] \mid M : \sigma \in T^\star\}$
     in Lemma 5.7 (line 933) and Theorem 5.18 cannot apply to untypable $\mathcal{EQ}^\eta$-reducts.
  2. Typability in $CL_\rightarrow$ is also not preserved under application of individually
     typable statements: for any variable $x$ and types $\sigma, \tau$, both
     $x : \sigma \to \tau \in CL_\rightarrow$ and $x : \sigma \in CL_\rightarrow$ hold (from
     separate bases), yet $xx : \tau \notin CL_\rightarrow$, blocking `(Ax 4)` in the closure
     step $[M] \in A^{\sigma \to \tau}, [N] \in A^\sigma \implies [MN] \in A^\tau$ of Lemma 5.7
     (line 937).
- **Machine-checked counterexamples**: `Papers.arxiv_2212_06675.not_isTypable_sii`,
  `Papers.arxiv_2212_06675.not_isTypable_combK_var_sii`,
  `Papers.arxiv_2212_06675.counterexample_typable_language_canonical_model`, and
  `Papers.arxiv_2212_06675.not_isTypable_self_app` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean).
- **Formalized statement**: In [`LCLSyntax.lean`](Papers/arxiv_2212_06675/LCLSyntax.lean), atomic formulas
  `Formula.atom M σ` range over all statements $M : \sigma$ ($M \in CL$, $\sigma \in \mathsf{Types}$),
  preserving the full intended scope of `(Ax 4)`, `(Ax 5)`, Lemma 5.7, and Theorems 5.1–5.19.
  The typability predicate `Papers.arxiv_2212_06675.Formula.IsTypableFormula` is retained
  separately for reference.

### 3. Transitivity Closure in Definition 2.2 (Extensional Weak Equality $=_{w,\eta}$)

- **Source location**: `main_arxiv.tex` (`arXiv:2212.06675`),
  Section 2.1, Definition 2.2 (line 248), and Section 2.2, Proposition 2.4 (line 320).
- **Note**: Definition 2.2 defines $Q =_{w,\eta} Q\{M_1/N_1, \dots, M_m/N_m\}$ by a
  single-stage simultaneous replacement of subterms $N_i$ by terms $M_i$ that have a common weak
  reduct after applying distinct fresh variables. Single-stage simultaneous replacement
  (`Papers.arxiv_2212_06675.Term.SimReplace`) is reflexive and symmetric, but not transitive,
  and therefore is strictly weaker than provability in $\mathcal{EQ}^\eta$ (Proposition 2.4).
  For example, $M_1 = \mathsf{K}(x_0 (\mathsf{S}\mathsf{K}\mathsf{K})) x_1$ reduces in one step
  to $M_2 = x_0 (\mathsf{S}\mathsf{K}\mathsf{K})$, and $M_2$ transforms by one subterm
  replacement ($\mathsf{S}\mathsf{K}\mathsf{K} \mapsto \mathsf{I}$) to $M_3 = x_0 \mathsf{I}$,
  so $M_1 = M_3$ is provable in $\mathcal{EQ}^\eta$, yet $(M_1, M_3)$ is not related by a single
  stage of simultaneous extensional replacement.
- **Machine-checked counterexample**:
  `Papers.arxiv_2212_06675.counterexample_single_stage_simReplace_not_transitive` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean).
- **Formalized statement**: `Papers.arxiv_2212_06675.Term.ExtWeakEq`
  (`Relation.ReflTransGen Term.SimReplace`) in [`Syntax.lean`](Papers/arxiv_2212_06675/Syntax.lean) and
  `Papers.arxiv_2212_06675.Term.eqEtaProves_iff_extWeakEq` in
  [`Equational.lean`](Papers/arxiv_2212_06675/Equational.lean), establishing the exact equivalence between
  $\mathcal{EQ}^\eta$ and the reflexive-transitive closure of Definition 2.2.

## Source & Attribution

- **Title**: Logic of Combinatory Logic
- **Author(s)**: Simona Kašterović, Silvia Ghilezan
- **Copyright**: Copyright © 2022 Simona Kašterović and Silvia Ghilezan (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2212.06675](https://arxiv.org/abs/2212.06675)
  (`arXiv:2212.06675`; staged from `main_arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed under CC BY 4.0 without warranties
  of any kind (see Section 5, Disclaimer of Warranties and Limitation of Liability, in the
  CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_06675.lean`,
  `Papers/arxiv_2212_06675/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and formalizing the mathematical definitions, statements, and proofs from the
  source preprint into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Formalization Notes

- **Coverage**: All formalizable definitions, lemmas, propositions, examples, remarks, and
  theorems of Sections 2–5 of `main_arxiv.tex` are formalized
  under `namespace Papers.arxiv_2212_06675`, including full proofs of the two cited equational
  equivalence propositions (Propositions 2.3 and 2.4 via Tait–Martin-Löf Church–Rosser confluence
  using `PaperLib.Logic.ProofTheory.Rewriting` and bracket abstraction for extensional weak
  equality) and universe-polymorphic soundness and completeness theorems across arbitrary model
  universes.
- **Canonical library bridges**: Confluence and Church–Rosser properties of one-step weak
  reduction (`Papers.arxiv_2212_06675.Term.isConfluent_step1`,
  `Papers.arxiv_2212_06675.Term.isChurchRosser_step1`) instantiate
  `PaperLib.Logic.ProofTheory.Rewriting`, and every $LCL$ applicative structure canonically
  induces a `CombinatoryAlgebra` from `PaperLib.Computability.TypeTheory.CombinatoryAlgebra`
  (`Papers.arxiv_2212_06675.ApplicativeStructure.toCombinatoryAlgebra`,
  `Papers.arxiv_2212_06675.ApplicativeStructure.iComb_eq_ci`).
- **Discrepancies**: Three minor statement discrepancies in the compiled preprint—most notably
  the conservativity target $CL_\rightarrow^=$ vs. $CL_\rightarrow$ in Theorem 5.19—are
  documented with machine-checked counterexamples and amended statements in
  [Formalization Notes](#formalization-notes) and [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean).
- **Prose remark omitted**: The passing remark in Section 4.3 (line 802) noting undecidability
  of provability in $\mathcal{EQ}^\eta$ is unproved informal commentary and is not formalized
  as a standalone theorem; the companion single-model reduction $\mathcal{EQ}^\eta \vdash M = N
  \iff \llbracket M \rrbracket_{\rho^\star} = \llbracket N \rrbracket_{\rho^\star}$ from the
  same paragraph is proved as
  `Papers.arxiv_2212_06675.eqEtaProves_iff_interp_eqTermModel`.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Syntax.lean`](Papers/arxiv_2212_06675/Syntax.lean) | Sections 2.1–2.2 | Untyped $CL$-terms, $FV(M)$, $M\{N/x\}$, $\triangleright_1$, $\triangleright_w$, $=_w$, $\mathcal{EQ}$, Proposition 2.3, $\mathcal{EQ}^\eta$, `ExtJoinable`, `SimReplace`, `ExtWeakEq` |
| [`Equational.lean`](Papers/arxiv_2212_06675/Equational.lean) | Sections 2.1–2.2 | Parallel weak reduction, Church–Rosser confluence (`Relation.IsConfluent`, `Relation.IsChurchRosser`), bracket abstraction, Proposition 2.4 (`eqEtaProves_iff_extWeakEq`) |
| [`SimpleTypes.lean`](Papers/arxiv_2212_06675/SimpleTypes.lean) | Section 2.3 & Section 5.3 | Simple types, statements, bases, $CL_\rightarrow$, Propositions 2.6 and 2.7, extensional system $CL_\rightarrow^=$, incompleteness counterexample for $CL_\rightarrow$ |
| [`LCLSyntax.lean`](Papers/arxiv_2212_06675/LCLSyntax.lean) | Sections 3.1–3.2 | $LCL$ formulas and connectives, axiom schemes `(Ax 1)`–`(Ax 8)`, proof sequences vs. derivation trees, Example 3.2, Proposition 3.3, consistency, Theorem 3.5 (Deduction Theorem) |
| [`Semantics.lean`](Papers/arxiv_2212_06675/Semantics.lean) | Section 3.3 & Section 4 | Applicative structures (`toCombinatoryAlgebra`, `ulift`), environments, models, term interpretation, Lemmas 3.10 and 3.11, satisfiability, semantic consequence, Theorems 4.1 and 4.2 (soundness & completeness of $\mathcal{EQ}^\eta$) |
| [`Completeness.lean`](Papers/arxiv_2212_06675/Completeness.lean) | Section 5 | Theorems 5.1–5.18 (soundness and Henkin–Lindenbaum completeness of $LCL$, soundness of $CL_\rightarrow$, soundness and completeness of $CL_\rightarrow^=$), amended Theorem 5.19 (conservativity of $LCL$ over $CL_\rightarrow^=$) |
| [`ErrataWitnesses.lean`](Papers/arxiv_2212_06675/ErrataWitnesses.lean) | `## Formalization Notes` | Machine-checked counterexamples for the three statement discrepancies in `## Formalization Notes` and joint non-vacuity checks |
| [`../arxiv_2212_06675.lean`](Papers/arxiv_2212_06675/) | Umbrella | Re-exports all modules of the formalization |
