# Formalization of `arXiv:2202.06118` — *Knots, Braids, and Knot Invariants*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Matthew Stevens, *Knots, Braids, and Knot Invariants* ([arXiv:2202.06118](https://arxiv.org/abs/2202.06118))
- **Source**: `confusion.tex` (`arXiv:2202.06118v1`, Fall 2021)
- **Modules**: `Papers/arxiv_2202_06118/*.lean` (namespace `Papers.arxiv_2202_06118`)
- **Axiom & Scope Status**: `0` errors, `0` warnings, `0` `sorry`s, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the two allowlisted `PaperLib` Reidemeister and Markov megatheorem axioms listed in [Axioms](#axioms). All definitions, propositions, examples, link-to-diagram-to-braid equivalences, Hecke-algebra reductions, trace recurrences, HOMFLY formulas, and cocenter spanning results in Sections 2–4 are formalized unconditionally (modulo those two external classical theorems; Alexander's theorem on planar diagrams in Section 2.3 and all results in Sections 2.2, 3, 3.1, and 4 depend only on standard Lean axioms). Two writhe-exponent sign discrepancies in the preprint's HOMFLY formulas are accompanied by compiled counterexamples and repaired theorems under [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: `confusion.tex` (*Knots, Braids, and Knot Invariants*, Matthew Stevens, Fall 2021, `arXiv:2202.06118v1`).

Each statement discrepancy documented below is backed by a compiling Lean 4 counterexample satisfying all standing assumptions of the preprint, together with the repaired Lean 4 theorem. Minor typographical and domain-boundary observations are recorded separately in [Minor Notation & Exposition Notes](#minor-notation--exposition-notes).

---

### Discrepancy 1 — Writhe Exponent Sign in the HOMFLY Normalization (Definition 2.18)

1. **Source location**: `confusion.tex`, Section 2.4.1 (`\subsubsection{HOMFLY Polynomial}`, Definition 2.18, lines 843–857):
   $$\mathrm{HOMFLY}(L) = (qa^{-1})^{n(B)}(-a)^{-w(B)}\mathrm{Tr}(B),$$
   where $n(B)$ is the number of strands in $B$ and $w(B)$ is the writhe (number of positive crossings minus number of negative crossings).
2. **Mathematical discrepancy & counterexample**:
   - Under the preprint's positive-crossing convention $\sigma_i \mapsto T_i$ (Section 2.3, lines 763–764; Definition 2.15, lines 797–805) and Jones–Ocneanu trace rules (Definition 2.16, line 819: positive stabilization multiplies $\mathrm{Tr}$ by $-q^{-1}$, negative stabilization multiplies $\mathrm{Tr}$ by $-q^{-1}a^2$, and a single unlinked loop evaluates to $\delta = (1 - a^2)/(1 - q^2)$), positive Markov stabilization $B \mapsto \mathrm{strandIncl}(B)\,\sigma_{\text{last}}$ increases both $n(B)$ and $w(B)$ by $1$ and multiplies $\mathrm{Tr}(B)$ by $-q^{-1}$.
   - With the factor $(-a)^{-w(B)}$, positive stabilization multiplies the right-hand side by $(qa^{-1})(-a)^{-1}(-q^{-1}) = a^{-2} \neq 1$, so the expression is not invariant under Markov equivalence and therefore does not define a link invariant of the closure $L$.
   - Concrete counterexample in $\mathbb{Q}(q, a)$: the $1$-strand trivial braid $\langle 0, 1 \rangle$ and the $2$-strand positive-kink braid $\langle 1, \sigma_0 \rangle$ are Markov equivalent (`TauCeti.markovEquiv_sigma_last_one_one`, both closing to the unknot), yet `paperHomflyRaw` evaluates to $(qa^{-1})\delta$ on $\langle 0, 1 \rangle$ and to $a^{-2}(qa^{-1})\delta$ on $\langle 1, \sigma_0 \rangle$.
3. **Compiled Lean counterexample** (`Papers/arxiv_2202_06118/BraidsAndHecke.lean`):
   - `Papers.arxiv_2202_06118.paperHomflyRaw`
   - `Papers.arxiv_2202_06118.paperHomflyRaw_not_markov_invariant`
4. **Repaired Lean definition & theorems** (`Papers/arxiv_2202_06118/BraidsAndHecke.lean`):
   - `Papers.arxiv_2202_06118.paperHomfly` (using $(-a)^{w(B)}$ in place of $(-a)^{-w(B)}$)
   - `Papers.arxiv_2202_06118.MarkovEquiv.paperHomfly_eq` (full Markov invariance)
   - `Papers.arxiv_2202_06118.paperHomfly_skein` (oriented HOMFLY skein relation)
   - `Papers.arxiv_2202_06118.paperHomfly_eq_eval₂_homfly` (specialization agreement with `TauCeti.MarkovBraid.homfly`)

---

### Discrepancy 2 — Writhe Exponent Sign in the Looped Coxeter Braid HOMFLY Formula (Section 3.1)

1. **Source location**: `confusion.tex`, Section 3.1 (`\subsection{Looped Coxeter Braid Trace Evaluation}`, line 945):
   $$\mathrm{HOMFLY}(CLCB_n) = (qa^{-1})^n(-a)^{-3n+4}\mathrm{Tr}(LCB_n).$$
2. **Mathematical discrepancy & counterexample**:
   - The looped Coxeter braid $LCB_n$ ($n \ge 2$) has $n$ strands and $w(LCB_n) = 3n - 4$ positive crossings (`closedBraidWrithe_loopedCoxeterBraid`, `closedBraidWrithe_paperLoopedCoxeterBraid`). Carrying forward the writhe-exponent sign from Definition 2.18 yields $(-a)^{-(3n-4)} = (-a)^{-3n+4}$ instead of $(-a)^{3n-4}$.
   - Concrete counterexample at $n = 2$ (specialized concretely to $q = 2$, $a = 3$ over $\mathbb{Q}$ in the compiled theorems below): $LCB_2 = \sigma_0^2$ has $w(LCB_2) = 2$, so `paperHomflyRaw` carries $(-a)^{-2}$ whereas the Markov-invariant `paperHomfly` carries $(-a)^2$, and the two differ whenever $a^4 \neq 1$.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2202_06118/LoopedCoxeter.lean`):
   - `Papers.arxiv_2202_06118.paperHomflyRaw_loopedCoxeterBraid`
   - `Papers.arxiv_2202_06118.paperHomflyRaw_loopedCoxeterBraid_ne_paperHomfly`
   - `Papers.arxiv_2202_06118.paperHomflyRaw_paperLoopedCoxeterBraid`
   - `Papers.arxiv_2202_06118.paperHomflyRaw_paperLoopedCoxeterBraid_ne_paperHomfly`
4. **Repaired Lean theorems** (`Papers/arxiv_2202_06118/LoopedCoxeter.lean`):
   - `Papers.arxiv_2202_06118.paperHomfly_loopedCoxeterBraid`
   - `Papers.arxiv_2202_06118.paperHomfly_paperLoopedCoxeterBraid`:
     `paperHomfly q a ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ = ((q : K) * ↑a⁻¹) ^ (k + 2) * (-(a : K)) ^ (3 * ((k + 2 : ℕ) : ℤ) - 4) * jonesOcneanuTrace q a (k + 2) (paperLcbHecke q (k + 2))` for every $n = k + 2 \ge 2$.

---

### Minor Notation & Exposition Notes

- **Non-empty link hypothesis in split union with the unknot** (`confusion.tex`, Section 2.2, Proposition 2.10, lines 671–677): the split-union identity $V(L \sqcup \mathrm{unknot}) = \frac{t - t^{-1}}{t^{-1/2} - t^{1/2}} V(L) = -(t^{1/2} + t^{-1/2}) V(L)$ holds for every link $L$ with at least one component (`0 < D.toPDCode.componentCount` in `jonesPolynomial_split_unknot`), since adjoining an unknot circle to the $0$-component empty diagram produces the $1$-component unknot with $V = 1$.
- **Rank domain for the two-step looped Coxeter recurrence** (`confusion.tex`, Section 3.1, line 897 and line 941): the paper notes $n > 3$ ($n \ge 4$) on line 897 before deriving $\mathrm{Tr}(LCB_n) = (-q - q^{-3})\mathrm{Tr}(LCB_{n-1}) - q^{-2}\mathrm{Tr}(LCB_{n-2})$ on line 941; because $LCB_k$ is defined for $k \ge 2$ (`n = m + 4` in `trace_loopedCoxeterBraid_recurrence` and `trace_paperLoopedCoxeterBraid_recurrence`), $n \ge 4$ is the exact domain on which $LCB_{n-2}$ is defined.
- **Looped Coxeter braid diagram orientation (`coxeter3.png` / Figure 17 vs. right-conjugate form)**: in Section 3 (`confusion.tex`, Figure 17 / `coxeter3.png`), $LCB_n$ places the outer loop on the rightmost strand ($\mathrm{strandIncl}(C_{n-1})\,C_n\,L_{\mathrm{right}}(n)$). We formalize both the literal Figure 17 braid `paperLoopedCoxeterBraid` (together with its Section 3.1 Hecke steps 1–4 `paperLcbHecke_step1`–`4` covering `coxeter5.png`–`coxeter23.png` at lines 899–933, intermediate braids `paperLcbBraid2`–`6`, trace evaluations `trace_paperLcbBraid3`/`5`/`6`, trace recurrence `trace_paperLoopedCoxeterBraid_recurrence`, and HOMFLY formula `paperHomfly_paperLoopedCoxeterBraid`) and the conjugate form `loopedCoxeterBraid = L_{\mathrm{right}}(n)\,C_n\,\mathrm{shift}_1(C_{n-1})`, proving exact conjugacy (`loopSweepRight_conj_paperLoopedCoxeterBraid`), Markov equivalence (`markovEquiv_paperLoopedCoxeterBraid_loopedCoxeterBraid`), and equal Jones–Ocneanu traces (`trace_paperLcbHecke_eq_trace_lcbHecke`).

## Source & Attribution

- **Title**: *Knots, Braids, and Knot Invariants*
- **Author(s)**: Matthew Stevens
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.06118 (`arXiv:2202.06118v1`); arXiv math.GT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

1. **Polygonal Links, Regular Projections & Reidemeister's Theorem (`LinksAndJones.lean`, `JonesPolynomial.lean`)**:
   - Models simple closed polygonal curves (`PolygonalCurve3D`, `IsSimplePolygonalCurve`), `m`-component polygonal links and knots in $\mathbb{R}^3$ (`PolygonalLink`, `PolygonalKnot`), elementary $\Delta$-deformations (`IsElementaryDeformation`) and their ambient isotopy realization (`exists_ambientIsotopy_of_isElementaryDeformation`), combinatorial link equivalence (`LinkEquiv`), planar $xy$-projections (`xyProjection`), regular link projections (`IsRegularLinkDiagram`), generic existence of regular projection directions (`exists_regular_projection_direction`), and cyclic rotation/reversal of oriented components (`rotateComponent`, `reverseComponent`).
   - Formalizes Reidemeister's theorem (`diagramOfRegular`, `isPlanar_diagramOfRegular`, `reidemeisterEquiv_diagramOfRegular_iff`), link-level descent of Reidemeister invariants (`linkInvariantOfReidemeister`, `jonesPolynomialLink`, `jonesPolynomialLink_eq_of_linkEquiv`, `jonesPolynomialLink_trianglePolygonalKnot`), and in `JonesPolynomial.lean` the three Jones skein axioms (`IsJonesInvariant`, `jonesPolynomial_isJonesInvariant`), braid-level Jones polynomial invariance and skein relation (`braidJonesPolynomial`, `MarkovEquiv.braidJonesPolynomial_eq`, `braidJonesPolynomial_skein`), the split-union unknot law (`jonesPolynomial_split_unknot`, `jonesPolynomial_braid_split_unknot`), and the skein evaluation $-t^{5/2} - t^{1/2}$ of the positive Hopf link (`hopfLinkBraid`, `jonesPolynomial_hopfLink`).
2. **Braid Groups, Type-A Hecke Algebras & the Jones–Ocneanu Trace (`BraidGroups.lean`, `BraidsAndHecke.lean`, `PolygonalHomfly.lean`)**:
   - Formalizes in `BraidGroups.lean` the Artin braid group presentation $B_n$ (`BraidGrp`, `braidGen`, `braidGen_comm`, `braidGen_braid`, `braidLift`), braid closures (`braidWordClosure`, `closedBraidComponentCount`, `closedBraidWrithe`, `markovEquiv_closure_reidemeisterEquiv`), concrete braid-closure realizations and component counts (`unknotWord`, `hopfLinkWord`, `trefoilWord`, `figureEightWord`), and Alexander's theorem on diagrams (`exists_reidemeisterEquiv_braidWord_closure`, `exists_reidemeisterEquiv_braidWord_closure_pos`, `exists_reidemeisterEquiv_markovBraid_closure`), with polygonal-link braiding (`exists_polygonalLink_braidWord_closure`, `exists_polygonalLink_markovBraid_closure`) in `PolygonalHomfly.lean`.
   - Formalizes in `BraidsAndHecke.lean` the type-A Hecke algebra $\mathbb{H}_n$ (`HeckeAlg`, `heckeGen`, `heckeUnit`, `heckeGen_sub_inv`, `heckeGen_mul_self`, `heckeGen_comm`, `heckeGen_braid`, `heckeOfBraid`), constructs the Jones–Ocneanu trace $\mathrm{Tr} : \mathbb{H}_n \to K$ (`jonesOcneanuTrace`) with concrete instantiation over $\mathbb{Q}(q, a)$ (`RationalFuncQA`, `ratQ`, `ratA`), proves the trace calculation for $1 \in \mathbb{H}_2$ (`jonesOcneanuTrace_two_one`), establishes Markov invariance (`MarkovEquiv.paperHomfly_eq`), skein identity (`paperHomfly_skein`), and specialization agreement (`paperHomfly_eq_eval₂_homfly`) for the repaired HOMFLY formula `paperHomfly`, descends via Alexander's and Markov's theorems to `linkHomfly`, and in `PolygonalHomfly.lean` descends to `polygonalLinkHomfly` (`polygonalLinkHomfly_rat_eq_of_linkEquiv`).
3. **Coxeter Braids, Looped Coxeter Braids & Trace Recurrences (`LoopedCoxeter.lean`)**:
   - Defines the Coxeter braid $C_n = \sigma_{n-2}\cdots\sigma_1\sigma_0$ (`coxeterBraid`), proves its cyclic strand permutation (`permHom_coxeterBraid_zero`, `permHom_coxeterBraid_succ`), writhe $n - 1$ (`closedBraidWrithe_coxeterBraid`), and single-component closure (`closedBraidComponentCount_coxeterBraid`), and proves by induction via positive Markov stabilizations that its closure is the unknot (`markovEquiv_coxeterBraid_unknot`).
   - Formalizes both the literal Figure 17 right-looped Coxeter braid `paperLoopedCoxeterBraid` ($n \ge 2$) and its conjugate `loopedCoxeterBraid`, proving their two-component permutation cycle decompositions (`closedBraidComponentCount_paperLoopedCoxeterBraid`, `closedBraidComponentCount_loopedCoxeterBraid`), positive crossing count $3n - 4$ (`closedBraidWrithe_paperLoopedCoxeterBraid`, `closedBraidWrithe_loopedCoxeterBraid`), conjugacy and Markov equivalence (`loopSweepRight_conj_paperLoopedCoxeterBraid`, `markovEquiv_paperLoopedCoxeterBraid_loopedCoxeterBraid`), the four-step Hecke algebra reductions into Braids 2–6 for $n \ge 4$ (`paperLcbHecke_step1`–`4`, `lcbHecke_step1`–`4`), trace evaluations for Braids 3, 5, and 6 (`trace_paperLcbBraid3`, `trace_paperLcbBraid5`, `trace_paperLcbBraid6`, and `lcbBraid3`/`5`/`6` counterparts), the second-order trace recurrence (`trace_paperLoopedCoxeterBraid_recurrence`, `trace_loopedCoxeterBraid_recurrence`), base cases $n = 2, 3$, and the HOMFLY formulas (`paperHomfly_paperLoopedCoxeterBraid`, `paperHomfly_loopedCoxeterBraid`).
4. **Trace Functions, Universal Trace & Coxeter Cycle Blocks (`UniversalTrace.lean`)**:
   - Formalizes $R$-linear trace functions on $\mathbb{H}_n$ (`IsTraceFunction`, `isTraceFunction_jonesOcneanuTrace`), the cocenter module $\Lambda_n = \mathbb{H}_n / [\mathbb{H}_n, \mathbb{H}_n]$ (`CocenterModule`), the universal trace (`universalTrace`), and its universal factorization property (`universalTrace_universal`, `jonesOcneanuTrace_factors_through_universalTrace`).
   - Transports cycle-block words to $\mathbb{H}_n$ (`heckeCycleBlock`), proves that their images span $\Lambda_n$ over every commutative ring $R$ (`span_universalTrace_heckeCycleBlock_eq_top`), and constructs the rank-$6$ partition witness $\mu = (3, 2, 1)$ (`partitionThreeTwoOne`).

## Source-to-Lean Correspondence

| Paper Item (`confusion.tex`, `arXiv:2202.06118v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Defs. 2.1–2.4 (Polygonal links, $\Delta$-moves, equivalence) | `LinksAndJones.lean` | `PolygonalCurve3D`, `IsSimplePolygonalCurve`, `PolygonalLink`, `PolygonalKnot`, `IsElementaryDeformation`, `LinkEquiv`, `linkEquiv_exists_ambientIsotopy_knot` |
| Sec. 2.1, Defs. 2.5–2.7 & Thm. 2.8 (Projections, orientation, Reidemeister's theorem) | `LinksAndJones.lean` | `xyProjection`, `IsRegularLinkDiagram`, `exists_regular_projection_direction`, `PolygonalLink.rotateComponent`, `PolygonalLink.reverseComponent`, `diagramOfRegular`, `reidemeisterEquiv_diagramOfRegular_iff` |
| Sec. 2.2, Def. 2.9, Prop. 2.10 & Ex. 2.11 (Jones polynomial, split unknot, Hopf link) | `JonesPolynomial.lean` | `IsJonesInvariant`, `jonesPolynomial_isJonesInvariant`, `jonesPolynomial_split_unknot`, `braidJonesPolynomial`, `hopfLinkBraid`, `jonesPolynomial_hopfLink` |
| Sec. 2.3, Defs. 2.12–2.13 & Thm. 2.14 (Braid groups, closure, Alexander's theorem) | `BraidGroups.lean`, `PolygonalHomfly.lean` | `BraidGrp`, `braidGen`, `braidWordClosure`, `closedBraidComponentCount`, `closedBraidWrithe`, `markovEquiv_closure_reidemeisterEquiv`, `exists_reidemeisterEquiv_braidWord_closure`, `exists_polygonalLink_braidWord_closure` |
| Sec. 2.4, Defs. 2.15–2.16, Ex. 2.17 & Def. 2.18 (Hecke algebra, Jones–Ocneanu trace, HOMFLY) | `BraidsAndHecke.lean`, `PolygonalHomfly.lean` | `HeckeAlg`, `heckeGen`, `jonesOcneanuTrace`, `jonesOcneanuTrace_two_one`, `RationalFuncQA`, `paperHomflyRaw`, `paperHomfly`, `paperHomflyRaw_not_markov_invariant`, `MarkovEquiv.paperHomfly_eq`, `linkHomfly`, `polygonalLinkHomfly` |
| Sec. 3, Coxeter braids & looped Coxeter braids $LCB_n$ (Fig. 17) | `LoopedCoxeter.lean` | `coxeterBraid`, `markovEquiv_coxeterBraid_unknot`, `paperLoopedCoxeterBraid`, `loopedCoxeterBraid`, `markovEquiv_paperLoopedCoxeterBraid_loopedCoxeterBraid`, `closedBraidComponentCount_paperLoopedCoxeterBraid`, `closedBraidWrithe_paperLoopedCoxeterBraid` |
| Sec. 3.1, Hecke reduction, trace recurrence (line 941) & HOMFLY formula (line 945) | `LoopedCoxeter.lean` | `paperLcbHecke_step1`–`4`, `trace_paperLcbBraid3`, `trace_paperLcbBraid5`, `trace_paperLcbBraid6`, `trace_paperLoopedCoxeterBraid_recurrence`, `paperHomfly_paperLoopedCoxeterBraid` |
| Sec. 4, Trace functions, universal trace into $\Lambda_n$ & Coxeter cycle-block spanning | `UniversalTrace.lean` | `IsTraceFunction`, `CocenterModule`, `universalTrace`, `universalTrace_universal`, `heckeCycleBlock`, `span_universalTrace_heckeCycleBlock_eq_top`, `partitionThreeTwoOne` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2202_06118/LinksAndJones.lean` | 583 |
| `Papers/arxiv_2202_06118/JonesPolynomial.lean` | 375 |
| `Papers/arxiv_2202_06118/BraidGroups.lean` | 312 |
| `Papers/arxiv_2202_06118/BraidsAndHecke.lean` | 648 |
| `Papers/arxiv_2202_06118/PolygonalHomfly.lean` | 148 |
| `Papers/arxiv_2202_06118/LoopedCoxeter.lean` | 1,460 |
| `Papers/arxiv_2202_06118/UniversalTrace.lean` | 445 |
| **Total (`Papers/arxiv_2202_06118/*.lean`)** | **3,971** |

## Axioms

Auditing all declarations under `Papers` via `lake exe PaperLib/axioms --root Papers` reports only the three standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with two allowlisted `PaperLib` megatheorems used in Section 2's classical polygonal-link and diagram-descent results:

1. **`KnotTheory.reidemeisterEquiv_toOrientedPDCode_iff`** (`PaperLib.KnotTheory.Reidemeister.ReidemeisterTheorem`): Reidemeister's theorem relating combinatorial equivalence (`LinkEquiv`) of polygonal links in $\mathbb{R}^3$ to oriented Reidemeister equivalence of their regular planar projection diagrams (also providing `KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode` as a `@[megatheorem_corollary]`). Used in `LinksAndJones.lean` (Section 2.1) and `PolygonalHomfly.lean` (polygonal-link descent).
2. **`PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure`** (`PaperLib.KnotTheory.Braid.AlexanderMarkov`, re-exported via `PaperLib.KnotTheory.Braid.MarkovTheorem`): Markov's theorem characterizing closed braids with Reidemeister-equivalent oriented PD-code closures up to Markov equivalence. Used in `BraidsAndHecke.lean` (for `linkHomfly`) and `PolygonalHomfly.lean` (for `polygonalLinkHomfly`).

The following modules depend **only on standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem dependencies:

- `Papers/arxiv_2202_06118/JonesPolynomial.lean` (Section 2.2: Jones skein axioms, split-unknot law, Hopf link evaluation)
- `Papers/arxiv_2202_06118/BraidGroups.lean` (Section 2.3: Artin braid groups, closures, and Alexander's theorem `exists_reidemeisterEquiv_braidWord_closure` on planar oriented diagrams, which is proved unconditionally in `PaperLib`)
- `Papers/arxiv_2202_06118/LoopedCoxeter.lean` (Sections 3 and 3.1: Coxeter braids, Figure 17 and conjugate looped Coxeter braids, 4-step Hecke reductions, trace recurrences, and HOMFLY formulas)
- `Papers/arxiv_2202_06118/UniversalTrace.lean` (Section 4: trace functions, universal trace into $\Lambda_n$, and Coxeter cycle-block spanning)

Within `BraidsAndHecke.lean`, all Hecke-algebra, Jones–Ocneanu trace, Markov-invariance, and HOMFLY skein theorems (`paperHomfly`, `MarkovEquiv.paperHomfly_eq`, `paperHomfly_skein`, `paperHomflyRaw_not_markov_invariant`) also depend only on standard Lean axioms; only the diagram-level descent `linkHomfly` relies on `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure`.
