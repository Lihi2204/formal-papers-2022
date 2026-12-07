# `arxiv-2212.01658`: *The Strategic Balance of Games in Logic*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jouko Väänänen, *The Strategic Balance of Games in Logic*
(`arXiv:2212.01658`, 2022-12-03, `arXiv math.LO`; original language: English; no local
`arxiv_metadata.json` version suffix is present).

All formalized theorems and counterexamples are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no megatheorem axioms, and
no conjecture axioms.

## Formalization Context

- **Axioms**: standard Lean axioms only (`lake exe axioms --module 'Papers.arxiv_2212_01658'`).
- **Formalization notes (Case 1 — omitted proof hypotheses in Theorem 3)**: The statement of Theorem 3 in
  `Vaananen_for_Abramsky_final.tex:213-214` omits two hypotheses assumed at the start of its
  proof (`Vaananen_for_Abramsky_final.tex:218`)—namely that the signature `L` is relational and
  `φ` is equality-free (`NNFNoEqual φ`). Formal counterexamples showing both hypotheses are needed
  under the stated rules of $\mathrm{MEG}(\phi)$, together with the sharp amended theorem
  `Papers.arxiv_2212_01658.meg_to_eval_translation`, are proved in
  `Papers/arxiv_2212_01658/ModelExistenceGame.lean` and documented in
  `## Formalization Notes`.
- **Expository remarks**: Informal survey paragraphs (e.g. generalized quantifiers, higher-order
  logic, team semantics, Kripke frames, pebble games, and Section 5 *Further work*) are descriptive
  background rather than formal claims in the source.

## Module Map

- [`Papers/arxiv_2212_01658.lean`](Papers/arxiv_2212_01658/): Root umbrella exporting all
  modules of the formalization.
- [`Syntax.lean`](Papers/arxiv_2212_01658/Syntax.lean): Negation Normal Form syntax and semantics for finitary
  first-order formulas (`FirstOrder.Language.NNFFormula`, `FirstOrder.Language.NNFSentence` from
  `PaperLib.ModelTheory.Semantics.SemiringSyntax`, `nnfRealize`, `nnfSentenceRealize`) and
  infinitary $L_{\infty\omega}$ / $L_{\omega_1\omega}$ formulas (`InfNNF`, `InfNNFSentence`,
  `InfNNFSentenceOmega`), syntactic fragments (`NNFNoEqual`, `NNFIsPositive`, `NNFIsExistential`,
  `NNFIsUniversal`, `NNFIsPropositional`, `InfNNF.IsPositive`, `InfNNF.IsExistential`,
  `InfNNF.IsUniversal`, `InfNNF.IsPropositional`), language-homomorphism transport
  (`LHom.onNNFFormula`, `LHom.onInfNNF`), and rank- and semantics-preserving bridges
  (`nnfToInfNNF`, `quantifierRank_nnfToBoundedFormula`, `boundedFormula_quantifierRank_toNNF`,
  `boundedFormula_realize_toNNF`) to Mathlib's `FirstOrder.Language.BoundedFormula` and `TauCeti`'s
  `FirstOrder.Language.BoundedFormulaInf`.
- [`EvalGame.lean`](Papers/arxiv_2212_01658/EvalGame.lean): Section 2 — the Evaluation Game $G(M, \phi)$
  (`EvalEloiseStrategy`, `EvalAbelardStrategy`), Tarskian equivalence, determinacy,
  compositionality equivalences, fragment move restrictions, submodel closure `T(M, τ)` and
  restriction (`EvalEloiseStrategy.restrict`), the Cub Game $G_T$, Kueker's club theorem
  (`CubEloiseStrategy.IsWinning.exists_isClub_subset`), Theorem 1 (`lowenheim_skolem_cub_game`),
  and the downward / club Löwenheim–Skolem corollaries (`nonempty_formulaSubmodels_of_nonempty`,
  `exists_isClub_subset_formulaSubmodels`).
- [`ModelExistenceGame.lean`](Papers/arxiv_2212_01658/ModelExistenceGame.lean): Section 3 — the Model Existence Game
  $\mathrm{MEG}(\phi)$ (`MEGEloiseStrategy`, `MEGAbelardStrategy`, `MEGPosition.HasContradiction`),
  determinacy (`megGame_determined`), Theorem 2 (`eval_to_meg_translation`, `megPhi`), repaired
  Theorem 3 (`meg_to_eval_translation`, `megEnumStrategy`, `MEGModelCarrier`, `megPsi`),
  counterexamples for equality and constants (`not_meg_model_existence_of_equal`,
  `not_meg_model_existence_of_constants`, `not_unrestricted_meg_to_eval_translation`,
  `not_relational_only_meg_to_eval_translation`, `not_noEqual_only_meg_to_eval_translation`),
  and joint non-vacuity (`exists_nontrivial_meg_translations`).
- [`EhrenfeuchtFraisseGame.lean`](Papers/arxiv_2212_01658/EhrenfeuchtFraisseGame.lean): Section 4 (first half) — literal
  agreement (`SameLiterals`), finite Ehrenfeucht–Fraïssé game $\mathrm{EF}_m(M, N)$
  (`EFEloiseStrategy`, `EFAbelardStrategy`), bijection with `TauCeti.EFStrategy` for relational
  signatures (`efEloiseStrategyWinningEquivTauCeti`), determinacy (`efGame_determined`),
  isomorphism, pure-set, and finite linear-order examples (`EFEloiseStrategy.ofEquiv`,
  `exists_efEloiseStrategy_isWinning_emptyLang`,
  `exists_efEloiseStrategy_isWinning_linearOrder`), and Theorem 4
  (`ef_and_eval_to_eval_translation`, `efEvalTheta`).
- [`DistinguishingFormula.lean`](Papers/arxiv_2212_01658/DistinguishingFormula.lean): Section 4 (second half) —
  Hintikka-style distinguishing formulas $\psi^{m, n}_{M, s}$ (`distFormula`, `distSentence`),
  quantifier-rank bounds (`qrank_distFormula_le`, `qrank_distFormula_eq`), Theorem 5
  (`ef_abelard_to_eval_distinguishing_sentence`, `distinguishingEloiseStrategy`,
  `distinguishingAbelardStrategy`), finite-relational first-order equivalence
  (`exists_sentence_equiv_distSentence`,
  `ef_abelard_to_eval_distinguishing_sentence_finite_relational`), and bridges to
  `FirstOrder.Language.BoundedRankEquiv` and `FirstOrder.Language.SentenceInf`.
- [`EFRefinements.lean`](Papers/arxiv_2212_01658/EFRefinements.lean): Sublanguage, existential (`EFForthEloiseStrategy`,
  `distExSentence`), and universal (`EFBackEloiseStrategy`, `distAllSentence`) refinements of
  Theorems 4 and 5 (`ef_and_eval_to_eval_sublanguage`,
  `ef_abelard_to_eval_distinguishing_sublanguage`, `efEvalThetaForth`,
  `ef_abelard_left_to_eval_existential_sentence`, `efEvalThetaBack`,
  `ef_abelard_right_to_eval_universal_sentence`), plus non-vacuity witness
  (`exists_nontrivial_ef_refinements`).
- [`PositiveRefinements.lean`](Papers/arxiv_2212_01658/PositiveRefinements.lean): Positive-fragment refinements of
  Theorems 4 and 5 (`AtomicPreserve`, `EFEloiseStrategy.IsPosWinning`,
  `EFAbelardStrategy.IsPosWinning`, `isWinning_efEvalTheta_of_isPositive`, `distPosSentence`,
  `ef_pos_abelard_to_eval_positive_sentence`) and non-vacuity witness
  (`exists_nontrivial_pos_and_ex_refinements`).

## Paper-to-Lean Correspondence

| Paper item | Location in `Vaananen_for_Abramsky_final.tex` | Lean declaration(s) |
|---|---|---|
| Evaluation Game $G(M, \phi)$, determinacy, Tarski truth | Sec. 2, L86–105 | `EvalEloiseStrategy`, `EvalAbelardStrategy`, `evalGame_determined`, `nonempty_evalEloiseStrategy_isWinning_iff_realize` |
| Compositionality & fragments | Sec. 2, L108–110 | `evalEloiseInfEquiv`, `evalEloiseSupEquiv`, `evalEloiseAllEquiv`, `evalEloiseExEquiv`, `noExMoves_of_isUniversal`, `noAllMoves_of_isExistential` |
| Cub Game $G_T$ & Kueker's Club Theorem | Sec. 2, L127–132 | `CubEloiseStrategy`, `EvalEloiseStrategy.tauClosedSubmodels`, `CubEloiseStrategy.IsWinning.exists_isClub_subset` |
| Theorem 1 & club LS | Sec. 2, L134–140 | `lsUpsilon`, `lowenheim_skolem_cub_game`, `nonempty_formulaSubmodels_of_nonempty`, `exists_isClub_subset_formulaSubmodels` |
| $\mathrm{MEG}(\phi)$ & determinacy | Sec. 3, L150–163 | `MEGEloiseStrategy`, `MEGAbelardStrategy`, `MEGPosition.HasContradiction`, `megGame_determined` |
| Theorem 2 ($\Phi : G(M,\phi) \to \mathrm{MEG}(\phi)$) | Sec. 3, L178–200 | `megPhi`, `isWinning_megPhi`, `eval_to_meg_translation` |
| Theorem 3 ($\sigma_0, M(\tau), \Psi$) + counterexamples | Sec. 3, L213–251 | `meg_to_eval_translation`, `megEnumStrategy`, `MEGModelCarrier`, `megPsi`, `not_unrestricted_meg_to_eval_translation` |
| $\mathrm{EF}_m(M, N)$, determinacy, isomorphism, pure-set & linear-order examples | Sec. 4, L272–292 | `EFEloiseStrategy`, `EFAbelardStrategy`, `efGame_determined`, `EFEloiseStrategy.ofEquiv`, `exists_efEloiseStrategy_isWinning_emptyLang`, `exists_efEloiseStrategy_isWinning_linearOrder` |
| Theorem 4 ($\Theta(\sigma, \tau)$) | Sec. 4, L307–353 | `efEvalTheta`, `isWinning_efEvalTheta`, `ef_and_eval_to_eval_translation` |
| Theorem 5 & finite-relational FO | Sec. 4, L367–414 | `distSentence`, `distinguishingEloiseStrategy`, `distinguishingAbelardStrategy`, `ef_abelard_to_eval_distinguishing_sentence`, `ef_abelard_to_eval_distinguishing_sentence_finite_relational` |
| Sublanguage, existential, universal & positive refinements | Sec. 4, L418–423 | `ef_and_eval_to_eval_sublanguage`, `ef_abelard_to_eval_distinguishing_sublanguage`, `efEvalThetaForth`, `ef_abelard_left_to_eval_existential_sentence`, `efEvalThetaBack`, `ef_abelard_right_to_eval_universal_sentence`, `isWinning_efEvalTheta_of_isPositive`, `ef_pos_abelard_to_eval_positive_sentence` |

## Formalization Notes

Source paper: Jouko Väänänen, *The Strategic Balance of Games in Logic*, `arXiv:2212.01658`
(2022-12-03; `Vaananen_for_Abramsky_final.tex`, no local
`arxiv_metadata.json` version suffix).

### 1. Theorem 3 (`Vaananen_for_Abramsky_final.tex:213-214`): Omitted Proof Hypotheses (`L` Relational and Equality-Free `φ`)

#### Nature of the discrepancy
The statement of Theorem 3 (`Vaananen_for_Abramsky_final.tex:213-214`) asserts the existence of
an enumeration strategy $\sigma_0$ for Abelard in $\mathrm{MEG}(\phi)$, a canonical model
$M(\tau)$, and a winning-preserving translation $\Psi(\tau)$ from $\mathrm{MEG}(\phi)$ to
$G(M(\tau), \phi)$ for a general first-order sentence $\phi$, while the proof immediately opens
(`Vaananen_for_Abramsky_final.tex:218`) with: *"To make the presentation a little easier, we
assume $\phi$ has a relational vocabulary and does not contain the identity symbol."*

Under the explicitly stated rules of $\mathrm{MEG}(\phi)$
(`Vaananen_for_Abramsky_final.tex:150-162`), universal moves only instantiate bound variables
with fresh constants $c_n \in C$ (not with arbitrary $L$-terms), and Abelard's contradiction
condition only detects complementary atomic/negated-atomic pairs $(\psi, s)$ and $(\neg\psi, s')$
agreeing on their assigned $C$-constants (without identity reflexivity or congruence rules). Under
those stated rules, both hypotheses from line 218 are genuinely required; the literal unrestricted
statement fails when either hypothesis is omitted.

#### Counterexamples formalized (standard Lean axioms)
All counterexamples below are proved in `Papers/arxiv_2212_01658/ModelExistenceGame.lean` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Necessity of the equality-free hypothesis (`NNFNoEqual φ`)**:
  - `Papers.arxiv_2212_01658.not_meg_model_existence_of_equal`: over `Language.empty`, the
    unsatisfiable sentence $\phi := \exists x\, (x \neq x)$ admits a winning strategy for Eloise
    in $\mathrm{MEG}(\phi)$, yet no `Language.empty`-structure satisfies $\phi$.
  - `Papers.arxiv_2212_01658.not_unrestricted_meg_to_eval_translation` and
    `Papers.arxiv_2212_01658.not_relational_only_meg_to_eval_translation`: formal refutations of
    the unrestricted and relational-only versions of Theorem 3.
- **Necessity of the relational-vocabulary hypothesis (`[L.IsRelational]`)**:
  - `Papers.arxiv_2212_01658.not_meg_model_existence_of_constants`: over `ConstUnaryLang` (one
    constant symbol $c$ and one unary relation symbol $R$), the equality-free unsatisfiable
    sentence $\phi := (\forall x\, R(x)) \wedge \neg R(c)$ admits a winning strategy for Eloise in
    $\mathrm{MEG}(\phi)$ (because universal moves only instantiate with $c_n \in C$ and never with
    $c$), yet no `ConstUnaryLang`-structure satisfies $\phi$.
  - `Papers.arxiv_2212_01658.not_noEqual_only_meg_to_eval_translation`: formal refutation of the
    equality-free-only version of Theorem 3.

#### Adjusted formulation formalized (standard Lean axioms)
- `Papers.arxiv_2212_01658.meg_to_eval_translation` (and `isWinning_megPsi` in
  `Papers/arxiv_2212_01658/ModelExistenceGame.lean`) faithfully formalizes Theorem 3 under the two
  hypotheses adopted in the paper's proof (`[L.IsRelational]` and `NNFNoEqual φ`).
- `Papers.arxiv_2212_01658.exists_nontrivial_meg_translations` verifies non-vacuity of both
  Theorem 2 and the amended Theorem 3 jointly on a nontrivial two-element binary relation
  structure (`Fin 2` with `≠`).

## Source & Attribution

- **Title**: The Strategic Balance of Games in Logic
- **Author**: Jouko Väänänen
- **Copyright**: Copyright © 2022 Jouko Väänänen
- **Source**: `arXiv:2212.01658v2` (<https://arxiv.org/abs/2212.01658>, 2022-12-03, `arXiv math.LO`;
  no local `arxiv_metadata.json` version suffix)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: As stated in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original material is provided
  without warranties of any kind (as-is and as-available).
- **Adaptation notice**: This directory contains an AI-generated Lean 4 formalization and
  accompanying documentation adapted from the arXiv preprint above, translating its definitions,
  theorem statements, and proofs into Lean 4. No endorsement by the original author is implied.
