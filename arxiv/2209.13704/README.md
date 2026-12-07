# Satisfiability Degrees for BCK-Algebras (`arXiv:2209.13704`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of C. Matthew Evans, *Satisfiability degrees for BCK-algebras*
(`arXiv:2209.13704v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the canonical `SubtractiveBCKAlgebra` carrier from
`PaperLib.Logic.QuantumAlgebra.SubtractiveBCK`.

## Source & Attribution

- **Title**: *Satisfiability degrees for BCK-algebras*
- **Author(s)**: C. Matthew Evans
- **Copyright**: Copyright © 2022 C. Matthew Evans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13704 (`arXiv:2209.13704v1`, submitted 2022-09-27); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- Every compiled definition, construction, lemma, proposition, theorem, corollary, and conjecture
  in `Sat_deg_for_BCK_algs.tex` (Sections 1–5 and Appendix) is
  formalized in `namespace Papers.arxiv_2209_13704` and exported via `Papers/arxiv_2209_13704.lean`.
- All proofs depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  including a self-contained proof of the Romanowska–Traczyk decomposition theorem for finite
  bounded commutative BCK-algebras (`romanowska_traczyk_bounded`).
- Two repairable discrepancies and one minor typographical slip in the source preprint are
  documented in [Formalization Notes](#formalization-notes), with formal counterexamples to the
  literal statements and complete proofs of the sharp repaired theorems:
  1. Theorems 2.2 and 3.2 and Corollaries 5.14 and 5.20 omit the boundedness hypothesis; they fail
     for unbounded finite commutative BCK-algebras ($\mathbf{2} \sqcup \mathbf{2}$ and
     $\mathbf{P}_n$) and hold for finite **bounded** commutative BCK-algebras.
  2. The double negation upper bound $\mathrm{dnd}(\mathbf{A}) \le (n-1)/n$ in Sections 1 and 4.2
     fails for bounded involutive non-commutative BCK-algebras (`InvolutiveNonCommFour`, order 4,
     $\mathrm{dnd} = 1$) and holds whenever double negation fails on $\mathbf{A}$.
  3. Theorem 5.18 contains a typographical slip writing $\mathrm{pid}(\mathbf{A})$ instead of
     $\mathrm{id}(\mathbf{A})$; the formalization proves the intended implicative-degree result.
- Open conjectures stated in the paper (Conjecture 4.8 on the double negation degree spectrum and
  Conjecture 5.7 on the commuting degree spectrum) are formalized as `Prop` definitions
  (`DoubleNegationSpectrumConjecture`, `CommutingDegreeSpectrumConjecture`), together with a formal
  proof (`exists_dnd_eq_rat_of_spectrumConjecture`) of the rational-realization consequence stated
  inside Conjecture 4.8.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `DoubleNegationSpectrumConjecture` (`exists_dnd_eq_rat_of_spectrumConjecture`),
  `CommutingDegreeSpectrumConjecture`.

## Module Map

- [`Papers/arxiv_2209_13704.lean`](Papers/arxiv_2209_13704/): umbrella module re-exporting all
  eight sub-modules.
- [`Papers/arxiv_2209_13704/Defs.lean`](Papers/arxiv_2209_13704/Defs.lean): Definitions 1.1–1.2 (`satSet`, `satDeg`,
  `HasFiniteSatGap`, `HasNoFiniteSatGap`), bounded/linear/positive-implicative/implicative
  BCK-algebras (`BoundedSubtractiveBCKAlgebra`, `IsLinearBCK`, `IsPositiveImplicative`,
  `IsImplicative`), derived negation/join (`bckNeg`, `bckJoin`), equational characterizations, and
  the five satisfiability degrees (`emd`, `dnd`, `cd`, `pid`, `idDeg`).
- [`Papers/arxiv_2209_13704/Constructions.lean`](Papers/arxiv_2209_13704/Constructions.lean): direct products of bounded
  BCK-algebras, indexed and binary BCK-unions (`IndexedBCKUnion`, `BCKUnion`), Iséki's top
  extension (`IsekiExt`) and maximality of its base ideal (`IsekiExt.baseIdeal_isMaximal`), finite
  BCK-chains `BCKChain` ($\mathbf{C}_n$), and Table 1 algebras `BCKTwo` ($\mathbf{2}$), `ThreeP`
  ($\mathbf{3}^{\mathrm{p}}$), and `ThreeC` ($\mathbf{3}^{\mathrm{c}}$).
- [`Papers/arxiv_2209_13704/Terms.lean`](Papers/arxiv_2209_13704/Terms.lean): first-order (bounded) BCK terms and equations
  (`BCKTerm`, `BCKEq`, `BoundedBCKTerm`, `BoundedBCKEq`), isomorphisms (`BCKEquiv`,
  `BoundedBCKEquiv`), isomorphism invariance of `satDeg`, and Lemma 3.1 product multiplicativity
  (`satDeg_prod`, `satDeg_pi`, `satDeg_bckEq_prod`, `satDeg_boundedBCKEq_prod`, `satDeg_bckEq_pi`,
  `satDeg_boundedBCKEq_pi`).
- [`Papers/arxiv_2209_13704/RomanowskaTraczyk.lean`](Papers/arxiv_2209_13704/RomanowskaTraczyk.lean): MV-addition and
  Boolean elements (`bckAdd`, `IsBooleanElem`), repaired Theorem 2.2 (`romanowska_traczyk_bounded`)
  and unbounded counterexample (`romanowska_traczyk_unbounded_counterexample`), repaired
  Theorem 3.2 (`sufficient_condition_bounded_comm`,
  `hasFiniteSatGap_of_sufficient_condition_bounded_comm`,
  `sufficient_condition_bounded_comm_bckEq`) and unbounded counterexample
  (`sufficient_condition_unbounded_counterexample`).
- [`Papers/arxiv_2209_13704/OneVariable.lean`](Papers/arxiv_2209_13704/OneVariable.lean): Section 4.1 excluded middle
  degree (Lemma 4.1 `emd_bckChain`, Theorem 4.2 `emd_eq_one_or_le_two_thirds` and
  `hasFiniteSatGap_emd`, Proposition 4.3 `hasFiniteSatGap_eqOneEq` and
  `hasFiniteSatGap_negEqOneEq`), Section 4.2 double negation degree (counterexample
  `InvolutiveNonCommFour` / `dnd_nonComm_upper_bound_counterexample`, sharp repair
  `dnd_le_max_bound_of_not_forall_bckNeg_bckNeg`, Theorem 4.5 `exists_bounded_nonComm_dnd_eq_min`,
  Theorem 4.6 `exists_bounded_nonComm_dnd_eq_max`, Corollary 4.7 `hasNoFiniteSatGap_dnd`,
  Conjecture 4.8 `DoubleNegationSpectrumConjecture` and `exists_dnd_eq_rat_of_spectrumConjecture`),
  and Appendix Lemma 6.1 (`EvansD`, `evansD_not_isCommutative`).
- [`Papers/arxiv_2209_13704/CommutingDegree.lean`](Papers/arxiv_2209_13704/CommutingDegree.lean): Section 5.1 commuting
  degree bounds and parity (`cd_ge_min_bound`, `cd_le_max_bound_of_not_isCommutative`,
  `even_card_compl_cdSet`), incomparable-nonzero-elements uniqueness
  (`bckSub_of_pairwise_incomparable`, `isImplicative_of_pairwise_incomparable`), Proposition 5.1
  (`cd_bckUnion`), Corollary 5.2 (`cd_bckUnion_bckTwo`), Theorem 5.3 (`MaxCDAlg`,
  `exists_nonComm_cd_eq_max`), Corollary 5.4 (`hasNoFiniteSatGap_cd`), Proposition 5.5
  (`cd_isekiExt`), Theorem 5.6 (`MinCDAlg`, `exists_cd_eq_min`), and Conjecture 5.7
  (`CommutingDegreeSpectrumConjecture`).
- [`Papers/arxiv_2209_13704/PositiveImplicativeDegree.lean`](Papers/arxiv_2209_13704/PositiveImplicativeDegree.lean):
  Section 5.2 positive implicative degree general, two-atom, and linear bounds (`IsBCKAtom`,
  `exists_bckAtom_le`, `pid_ge_min_bound`, `pid_gt_min_bound_of_two_atoms`,
  `pid_le_max_bound_of_not_isPositiveImplicative`, `pid_ge_linear_bound`), Proposition 5.8
  (`pid_bckUnion`, `pid_bckUnion_bckTwo`), Theorem 5.9 (`MaxPIDAlg`, `exists_pid_eq_max`,
  `hasNoFiniteSatGap_pid`), Proposition 5.10 (`pid_isekiExt`, `MaxPIDLinearAlg`), Theorem 5.11
  (`EvansQ`, `evansQ_isCommutative`, `evansQ_one_equiv_threeC`, `exists_pid_eq_min`), Theorem 5.12
  (`pid_bckChain`, `exists_linear_pid_eq_min`), Corollary 5.13 (`pid_linear_bounds`), and repaired
  Corollary 5.14 (`hasFiniteSatGap_pid_bounded_comm`, `pid_unbounded_comm_counterexample`,
  `hasNoFiniteSatGap_pid_unbounded_comm`).
- [`Papers/arxiv_2209_13704/ImplicativeDegree.lean`](Papers/arxiv_2209_13704/ImplicativeDegree.lean): Section 5.3
  implicative degree bounds (`idDeg_ge_min_bound`, `idDeg_gt_min_bound_of_two_atoms`,
  `idDeg_le_max_bound_of_not_isImplicative`, `idDeg_ge_linear_bound`), commutative duality
  (`idDeg_eq_pid_of_isCommutative`), Proposition 5.15 (`idDeg_bckUnion`, `idDeg_bckUnion_bckTwo`),
  Theorem 5.16 (`exists_idDeg_eq_max`, `hasNoFiniteSatGap_idDeg`), Theorem 5.17
  (`exists_idDeg_eq_min`), Theorem 5.18 (`idDeg_bckChain`, `exists_linear_idDeg_eq_min`),
  Corollary 5.19 (`idDeg_linear_bounds`), and repaired Corollary 5.20
  (`hasFiniteSatGap_idDeg_bounded_comm`, `idDeg_unbounded_comm_counterexample`,
  `hasNoFiniteSatGap_idDeg_unbounded_comm`).

## Formalization Notes

All source references below are to the compiled LaTeX source
`Sat_deg_for_BCK_algs.tex` of C. Matthew Evans,
*Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704v1`). The first two items below are
repairable by sharpening a hypothesis—in each case we formalize both a concrete counterexample to
the literal compiled statement and a complete proof of the repaired theorem under standard Lean
axioms—and the third notes a minor typographical slip resolved in favor of the intended statement.

### 1. Missing boundedness hypothesis in Theorems 2.2, 3.2 and Corollaries 5.14, 5.20

- **Source locations**:
  - Theorem 2.2 (`Sat_deg_for_BCK_algs.tex:219-221`): *"Every finite commutative
    BCK-algebra is a product of BCK-chains."*
  - Theorem 3.2 (`Sat_deg_for_BCK_algs.tex:244-252`): states the
    sufficient condition for a finite satisfiability gap *"among commutative BCK-algebras"* using
    Theorem 2.2.
  - Corollary 5.14 (`Sat_deg_for_BCK_algs.tex:690-696`):
    claims $(\mathrm{E}_1)$ has finite satisfiability gap $1/9$ *"in the language of commutative
    BCK-algebras"*.
  - Corollary 5.20 (`Sat_deg_for_BCK_algs.tex:764-766`):
    claims $(\mathrm{I})$ has finite satisfiability gap $1/9$ *"in the language of commutative
    BCK-algebras"*.
- **Mathematical discrepancy**:
  - The Romanowska–Traczyk decomposition theorem (1980) applies to finite **bounded** commutative
    BCK-algebras (equivalently, finite MV-algebras). A finite direct product of finite BCK-chains
    $\mathbf{C}_{j_i}$ always has a greatest element, whereas the 3-element commutative
    BCK-algebra $\mathbf{2} \sqcup \mathbf{2}$ has two incomparable maximal elements and no
    greatest element, so it is not isomorphic to any finite product of BCK-chains.
  - Consequently, Theorem 3.2 and Corollaries 5.14 and 5.20 fail for unbounded finite commutative
    BCK-algebras. Indeed, the paper's own family $\mathbf{P}_3 = \mathbf{3}^{\mathrm{c}}$,
    $\mathbf{P}_{n+1} = \mathbf{P}_n \sqcup \mathbf{2}$ consists of finite commutative
    BCK-algebras (since $\mathbf{3}^{\mathrm{c}}$ and $\mathbf{2}$ are commutative and BCK-union
    preserves commutativity) satisfying
    $\mathrm{pid}(\mathbf{P}_n) = \mathrm{id}(\mathbf{P}_n) = (n^2 - 1)/n^2 \to 1$. Already
    $\mathbf{P}_4 = \mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ has degree $15/16 \in (8/9, 1)$,
    and in fact neither $(\mathrm{E}_1)$ nor $(\mathrm{I})$ has any finite satisfiability gap in
    the class of all finite (possibly unbounded) commutative BCK-algebras.
- **Counterexamples formalized**:
  - `Papers.arxiv_2209_13704.romanowska_traczyk_unbounded_counterexample`
    (`Papers/arxiv_2209_13704/RomanowskaTraczyk.lean`): $\mathbf{2} \sqcup \mathbf{2}$ is finite
    and commutative, has no greatest element (`bckUnion_bckTwo_not_bounded`), and is not isomorphic
    to any finite product of finite BCK-chains.
  - `Papers.arxiv_2209_13704.sufficient_condition_unbounded_counterexample`
    (`Papers/arxiv_2209_13704/RomanowskaTraczyk.lean`): for $(\mathrm{E}_1)$, $\max \mathcal{D} =
    8/9$ at $\mathbf{C}_3$, yet $\mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ is finite commutative
    with $\mathrm{ds}(\mathrm{E}_1, \mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}) = 15/16 \in (8/9, 1)$.
  - `Papers.arxiv_2209_13704.pid_unbounded_comm_counterexample` and
    `Papers.arxiv_2209_13704.pid_unbounded_comm_hasNoFiniteSatGap`
    (`Papers/arxiv_2209_13704/PositiveImplicativeDegree.lean`).
  - `Papers.arxiv_2209_13704.idDeg_unbounded_comm_counterexample` and
    `Papers.arxiv_2209_13704.idDeg_unbounded_comm_hasNoFiniteSatGap`
    (`Papers/arxiv_2209_13704/ImplicativeDegree.lean`).
- **Sharp repair formalized**:
  Adding the boundedness hypothesis (`BoundedSubtractiveBCKAlgebra`), all four results hold
  unconditionally:
  - `Papers.arxiv_2209_13704.romanowska_traczyk_bounded`
  - `Papers.arxiv_2209_13704.sufficient_condition_bounded_comm`,
    `Papers.arxiv_2209_13704.hasFiniteSatGap_of_sufficient_condition_bounded_comm`,
    `Papers.arxiv_2209_13704.sufficient_condition_bounded_comm_bckEq`
  - `Papers.arxiv_2209_13704.pid_eq_one_or_le_eight_ninths_of_bounded_comm`,
    `Papers.arxiv_2209_13704.hasFiniteSatGap_pid_bounded_comm`
  - `Papers.arxiv_2209_13704.idDeg_eq_one_or_le_eight_ninths_of_bounded_comm`,
    `Papers.arxiv_2209_13704.hasFiniteSatGap_idDeg_bounded_comm`

### 2. Upper bound $\mathrm{dnd}(\mathbf{A}) \le (n-1)/n$ for bounded non-commutative BCK-algebras

- **Source locations**:
  - Section 1 summary bullet (`Sat_deg_for_BCK_algs.tex:127`): *"If $\mathbf{A}$ is
    non-commutative and bounded, then $\frac{2}{n} \le \mathrm{dnd}(\mathbf{A}) \le
    \frac{n-1}{n}$."*
  - Section 4.2 (`Sat_deg_for_BCK_algs.tex:316`): *"But if $\mathbf{A}$ is non-commutative then we
    have $\frac{2}{n} \le \mathrm{dnd}(\mathbf{A}) \le \frac{n-1}{n}$."*
- **Mathematical discrepancy**:
  Every bounded commutative BCK-algebra satisfies double negation $\neg\neg x = x$, but the
  converse fails: there exist bounded **non-commutative** BCK-algebras that are involutive
  ($\neg\neg x = x$ for all $x$) and therefore have $\mathrm{dnd}(\mathbf{A}) = 1 > (n-1)/n$.
  Specifically, the 4-element linear bounded BCK-algebra on $\{0, 1, 2, 3\}$ with $x \cdot 0 = x$,
  $x \cdot y = 0$ for $x \le y$, $2 \cdot 1 = 2$, $3 \cdot 1 = 2$, and $3 \cdot 2 = 1$ satisfies
  $\neg\neg x = x$ for every $x \in \{0, 1, 2, 3\}$ (so $\mathrm{dnd} = 1 > 3/4$), yet
  $1 \wedge 2 = 2 \cdot (2 \cdot 1) = 0 \ne 1 = 1 \cdot (1 \cdot 2) = 2 \wedge 1$.
- **Counterexample formalized**:
  - `Papers.arxiv_2209_13704.InvolutiveNonCommFour` and
    `Papers.arxiv_2209_13704.dnd_nonComm_upper_bound_counterexample`
    (`Papers/arxiv_2209_13704/OneVariable.lean`).
- **Sharp repair formalized**:
  Replacing "non-commutative" with "fails double negation" ($\neg \forall x,\, \neg\neg x = x$):
  - `Papers.arxiv_2209_13704.dnd_le_max_bound_of_not_forall_bckNeg_bckNeg` and
    `Papers.arxiv_2209_13704.dnd_bounds_of_not_forall_bckNeg_bckNeg`
    (`Papers/arxiv_2209_13704/OneVariable.lean`).

### 3. Typographical slip in Theorem 5.18 ($\mathrm{pid}$ vs. $\mathrm{id}$)

- **Source location**:
  - Theorem 5.18 (`Sat_deg_for_BCK_algs.tex:741-756`, Section 5.3 *Implicative degree*): the
    statement reads *"Among linear BCK-algebras, there is an algebra $\mathbf{A}$ of order $n$
    realizing the lower bound $\mathrm{pid}(\mathbf{A}) = \frac{n^2+3n-2}{2n^2}$ for $n \ge 3$."*
- **Clarification**:
  In context—immediately following the lower bound $\mathrm{id}(\mathbf{A}) \ge
  \frac{n^2+3n-2}{2n^2}$ for linear BCK-algebras and concluding $\mathrm{id}(\mathbf{C}_{n+1}) =
  \frac{(n+1)^2+3(n+1)-2}{2(n+1)^2}$ at the end of the proof—writing $\mathrm{pid}$ in the
  statement (and in the inductive hypothesis of the proof, along with $P(\mathbf{C}_{n+1})$ for
  $I(\mathbf{C}_{n+1})$) is a minor typographical carry-over from Theorem 5.12.
- **Formalization**:
  `Papers.arxiv_2209_13704.idDeg_bckChain` and
  `Papers.arxiv_2209_13704.exists_linear_idDeg_eq_min`
  (`Papers/arxiv_2209_13704/ImplicativeDegree.lean`) prove the intended implicative-degree
  result $\mathrm{id}(\mathbf{A}) = (n^2 + 3n - 2)/(2n^2)$ for all $n \ge 3$ via $\mathbf{C}_n$.
