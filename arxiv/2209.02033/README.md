# Formalization of `arXiv:2209.02033v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of
their outer automorphism groups* (`arXiv:2209.02033v2`, submitted 2022, v2 revised 2023;
DOI `10.1112/blms.12975`, *Bulletin of the London Mathematical Society*).

## Overview & Scope

This formalization covers all definitions, constructions, lemmas, theorems, corollaries, Appendix A
small-graph realizations, and the Section 4 index remark of `main.tex`
using canonical right-angled Artin group (`SimpleGraph.RightAngledArtinGroup`) and outer
automorphism group (`MulAut.OutAut`) carriers.

- **Proved strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`;
  zero megatheorems):
  - The full Wade--Brück finite-index criterion and quotient semidirect product isomorphism
    (Theorem 2.2, `main.tex:124-133`), including the infinite-graph sharpness counterexample in
    `PaperLib.GroupTheory.RightAngledArtin.OuterAut.WadeBruck`.
  - The full Day--Wade characterization of when $\mathrm{PSO}(A_\Gamma)$ is a right-angled Artin
    group and its identification with $A_{\Theta(\Gamma)}$ (Theorem 2.5,
    `PaperLib.GroupTheory.RightAngledArtin.OuterAut.DayWade`), proved unconditionally under
    standard Lean axioms via simultaneous root-block decomposition (`CycleObstruction`),
    Toinet's presentation (`ToinetPresentation`), and the forest cut-basis isomorphism
    (`DayWadeEquiv`).
  - All combinatorial constructions and structural proofs for $\Gamma(\Lambda)$,
    $\Gamma'(\Lambda)$, $\Gamma_1$, $\Gamma_2$, $\Gamma_3$, and $K_1$: deleted-star components,
    support-graph acyclicity, Day--Wade graph isomorphisms $\Theta(\Gamma) \cong \Lambda$,
    Theorem A, Theorems 3.1 and 3.4, Lemmas 3.2, 3.3, 3.5, 3.6, and 3.7, Corollary 3.8 (both
    for $n \ge 3$ and for all finite graphs), the complete-graph remark (`main.tex:162-164`), all
    Appendix A realizations ($n \in \{0, 1, 2\}$), the Section 4 coset bijection and index
    equality (`main.tex:904-908`), and the formal counterexample to the literal
    `min(N(v) - 1, 0)` typo at `main.tex:155`.

See `## Formalization Notes` for the single typographic discrepancy in `main.tex:155` and its formal
counterexample.

## Module Structure

### Reusable Library Modules (`PaperLib/GroupTheory/RightAngledArtin/OuterAut/`)
- `Basic.lean`: closed/deleted stars, elementary automorphisms (inversions, graph automorphisms,
  left/right transvections, partial conjugations), `PSA(A(Γ))`, `PSO(A(Γ))`, abelianization
  representation, and semidirect product `(ℤ/2ℤ)^V ⋊ Aut(Γ)`.
- `SupportGraph.lean`: separating intersections of links (`IsSILPair`), support graphs
  (`supportGraph`), the Day--Wade graph (`dayWadeGraph`), graph-isomorphism transport, and
  benchmarks on complete graphs, $\bot_3$, and $\bot_4$.
- `WadeBruck.lean`: complete proof of the Wade--Brück finite-index criterion, exact quotient
  isomorphism $\mathrm{Out}(A_\Gamma) / \mathrm{PSO}(A_\Gamma) \cong (\mathbb{Z}/2\mathbb{Z})^V
  \rtimes \mathrm{Aut}(\Gamma)$, index formula, and finiteness sharpness via an infinite disjoint
  union of $5$-cycles (all under standard Lean axioms).
- `DayWade.lean`: complete proof of Day--Wade Theorem 5.12, corollaries, unconditional
  complete-graph base case, and finiteness sharpness via the countably infinite join of $P_5$
  (all under standard Lean axioms).

### Paper Modules (`Papers/arxiv_2209_02033/`, namespace `Papers.arxiv_2209_02033`)
- `Construction.lean`: $\Gamma(\Lambda)$ (`gammaGraph`) for $n \ge 3$, support-graph acyclicity,
  Day--Wade graph isomorphism (`dayWadeGraphGammaEquiv`), and transvection freedom
  (`no_transvections_gammaGraph`).
- `RigidConstruction.lean`: $\Gamma'(\Lambda)$ (`gammaPrimeGraph`) for $n \ge 3$, support-graph
  acyclicity, Day--Wade graph isomorphism (`dayWadeGraphGammaPrimeEquiv`), and transvection freedom
  (`no_transvections_gammaPrimeGraph`).
- `RigidAutomorphisms.lean`: proof that $\Gamma'(\Lambda)$ has no nontrivial graph automorphisms
  (`subsingleton_aut_gammaPrimeGraph`, Lemma 3.7).
- `SmallGraphs.lean`: Appendix A graphs $\Gamma_1$, $\Gamma_2$, $\Gamma_3$, and $K_1$ for all
  graphs with $n < 3$ vertices.
- `MainResults.lean`: assembly of Theorems A, 2.2, 2.5, 3.1, 3.4, Lemmas 3.2, 3.3, 3.5, 3.6, 3.7,
  Corollary 3.8, Appendix A realizations, Section 4 index remark, `main.tex:155` counterexample,
  and `C₄` joint non-vacuity witness.

## Main Result Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2209_02033.*`) |
|:--- |:--- |
| Theorem A (`thm:anyraagisfinindsubgrofoutraagintro`) | `theorem_A_raag_finiteIndex_subgroup_out` |
| Theorem 2.2 (`thm:condforfiniteindex`) & quotient (`main.tex:132`) | `theorem_2_2_finiteIndex_iff`, `theorem_2_2_quotient_equiv` |
| Theorem 2.5 (`thm:condforpsobeingaraag`) & remark (`main.tex:162-164`) | `theorem_2_5_pso_isRaag_iff`, `theorem_2_5_pso_equiv_dayWade`, `remark_complete_graph_pso_trivial` |
| Theorem 3.1 (`thm:anyraagisfinindsubgrofoutraag`) | `theorem_3_1_exists_graph_pso_equiv_finiteIndex` |
| Lemma 3.2 (`lem:PSOAGammaisALambda`) | `lemma_3_2_pso_gammaGraph_equiv` |
| Lemma 3.3 (`lem:PSOAGammahasfiniteindex`) | `lemma_3_3_pso_gammaGraph_finiteIndex` |
| Theorem 3.4 (`thm:anyraagisfinindsubgrofoutraagnographauto`) | `theorem_3_4_exists_rigid_graph` |
| Lemma 3.5 (`lem:PSOAGamma'isALambda`) | `lemma_3_5_pso_gammaPrimeGraph_equiv` |
| Lemma 3.6 (`lem:PSOAGamma'hasfiniteindex`) | `lemma_3_6_pso_gammaPrimeGraph_finiteIndex` |
| Lemma 3.7 (`lem:Gamma'hasnographautos`) | `lemma_3_7_gammaPrimeGraph_no_nontrivial_aut`, `subsingleton_aut_gammaPrimeGraph` |
| Corollary 3.8 (`cor:structureofquotient`) & general form (`main.tex:79,885`) | `corollary_3_8_normal_pso_gammaPrimeGraph`, `corollary_3_8_quotient_equiv`, `corollary_3_8_index`, `corollary_3_8_all_graphs` |
| Section 4 index remark (`main.tex:904-908`) | `section_4_outQuotient_equiv_autQuotient`, `section_4_index_pso_eq_index_psa` |
| Appendix A (`app:smallgraphs`) | `appendix_A_empty_graph`, `appendix_A_smallGamma1`, `appendix_A_smallGamma2`, `appendix_A_smallGamma3` |
| Formalization note (`main.tex:155`) | `erratum_smallGamma1_literalMinDayWade_isEmpty`, `erratum_smallGamma1_pso_nontrivial`, `erratum_main_tex_155_counterexample` |

## Formalization Notes

Source: Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer automorphism groups*, `arXiv:2209.02033v2`, DOI `10.1112/blms.12975` (`main.tex`).

### 1. Type II Vertex Index Bound in the Day--Wade Graph (`main.tex:155`)

- **Location**: Section 2.3.2, definition of the Day--Wade graph $\Theta(\Gamma)$, `main.tex`, line 155.
- **Source statement**: For each vertex $v \in V(\Gamma)$, the source defines Type II vertices as
  $\beta_1^v, \dots, \beta_{\min(N(v)-1, 0)}^v$, where $N(v)$ is the number of connected components
  of the support graph $S_v^\Gamma$, with the explanation *"We take the minimum with $0$ to avoid
  the special case $N(v) = 0$."*
- **Note**: Taking the minimum with $0$ gives $\min(N(v) - 1, 0) \le 0$ for every integer
  $N(v)$, yielding zero Type II vertices even when $N(v) \ge 2$ (whereas the author's own proofs at
  `main.tex:691` and `main.tex:914` use a Type II vertex $\beta_1^v$ whenever $N(v) = 2$). Reading
  line 155 literally makes Theorem 2.5 (`thm:condforpsobeingaraag`) false on finite non-empty
  graphs with acyclic support graphs.
- **Formal counterexample**: In `Papers/arxiv_2209_02033/MainResults.lean`, using the 11-vertex
  finite non-empty graph $\Gamma_1$ (`smallGamma1`, Appendix A, Figure A.1a), which satisfies all
  standing assumptions of the paper and has every support graph acyclic:
  - `erratum_smallGamma1_literalMinDayWade_isEmpty` proves
    $N(v_9) = 2$, $\min(N(v_9) - 1, 0) = 0 \ne 1 = \max(N(v_9) - 1, 0)$, and that the literal
    $\min$-indexed Day--Wade graph `literalMinDayWadeGraph smallGamma1` has empty vertex set (hence
    trivial right-angled Artin group);
  - `erratum_smallGamma1_pso_nontrivial` proves directly under standard Lean axioms that
    $\mathrm{PSO}(A_{\Gamma_1})$ is nontrivial (witnessed by the partial conjugation of
    $\{v_1, v_2, v_3\}$ by $v_9$);
  - `erratum_main_tex_155_counterexample` concludes under standard Lean axioms that
    $\mathrm{PSO}(A_{\Gamma_1}) \not\cong A_{\Theta_{\min}(\Gamma_1)}$.
- **Formalization**: Replace $\min(N(v) - 1, 0)$ with $\max(N(v) - 1, 0)$, matching Day--Wade (2018,
  Definition 5.4) and the paper's own arguments at `main.tex:691` and `main.tex:914`. In Lean, this
  is formalized using natural-number truncated subtraction `supportGraphComponentCount Γ v - 1`
  (`DayWadeVertex.typeII` in `PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph`),
  under which `dayWadeGraph smallGamma1 ≃g (⊥ : SimpleGraph (Fin 1))` and Theorem 2.5 holds.

## Source & Attribution

- **Title**: *Right-angled Artin groups as finite-index subgroups of their outer automorphism groups*
- **Author(s)**: Manuel Wiedmer
- **Copyright**: Copyright © 2022 Manuel Wiedmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02033 (`arXiv:2209.02033v2`); DOI: https://doi.org/10.1112/blms.12975; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
