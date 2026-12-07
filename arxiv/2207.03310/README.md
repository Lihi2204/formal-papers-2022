# Conic Frameworks Infinitesimal Rigidity (`arXiv:2207.03310v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conic Frameworks Infinitesimal Rigidity* by Colin Cros,
Pierre-Olivier Amblard, Christophe Prieur, and Jean-François Da Rocha (`arXiv:2207.03310v1`,
2022-07-07).

## Formalization Notes

The notes below record two discrepancies identified during formalization of Colin Cros,
Pierre-Olivier Amblard, Christophe Prieur, and Jean-François Da Rocha, *Conic Frameworks
Infinitesimal Rigidity* (`arXiv:2207.03310v1`), against the compiled LaTeX source
`article.tex`. Both the counterexamples and the repaired
constructions compile in Lean 4 under standard Lean axioms.

---

### 1. Backward Sequential Swap in the Proof of Lemma 4.13 (`article.tex` L794–798)

#### Note

The statement of Lemma 4.13 (`article.tex` L784–788)
is true as stated. However, the second half of its proof (`article.tex` L794–798) constructs a
sequence of pairs $(u_i v_i, w_i z_i) \in E_H \times E_G$ for $i = 0, \dots, K - 1$ by applying
Lemma 4.12 against the **initial** graph $G$, and then proposes exchanging a decreasing
subsequence $(u_{\sigma(0)} v_{\sigma(0)}, w_{\sigma(0)} z_{\sigma(0)}), \dots$ sequentially on
$G$, asserting *"By construction, each exchange preserves the minimal rigidity of $G$"*.

That assertion does not hold in general: performing an earlier swap in the backward sequence
modifies $G$ (replacing $w_{\sigma(0)} z_{\sigma(0)}$ with $u_{\sigma(0)} v_{\sigma(0)}$), which
can invalidate a previously selected swap $(u_{\sigma(1)} v_{\sigma(1)}, w_{\sigma(1)} z_{\sigma(1)})$
that was only guaranteed to preserve minimal rigidity relative to the original graph $G$.

#### Counterexample (`Papers/arxiv-2207.03310/DecompositionExamples.lean`)

In section `Lemma413Counterexample` (`d = 2`, $V = \mathrm{Fin}\ 7$):

- `erratumSevenG` ($G$, 11 edges: `{02, 03, 12, 13, 04, 05, 06, 15, 16, 45, 46}`) is minimally
  rigid in $\mathbb{R}^2$ (`isMinimallyRigidGraph_erratumSevenG`).
- `erratumSevenH` ($H$, 6 edges: `{01, 12, 02, 23, 34, 56}`) has 2 connected components
  $U_0 = \{0, 1, 2, 3, 4\}$ and $\{5, 6\}$ (`natCard_connectedComponent_erratumSevenH`), with
  cycle $\mathcal{C} = \{0, 1, 2\} \subseteq U_0$.
- $G \cup H = G^{**} \cup H^{**}$ (`ofUnion_erratumSevenStar_eq`), where `erratumSevenGStar` is
  minimally rigid (`isMinimallyRigidGraph_erratumSevenGStar`) and `erratumSevenHStar` is a
  spanning tree (`isTree_erratumSevenHStar`), so $G \cup H$ is minimally rigid in $\mathbb{R}^2$
  (`isMinimallyRigidIn_erratumSeven`).
- At selection step $i = 0$ on $U_0 = \{0, 1, 2, 3, 4\}$, the swap $(u_0 v_0, w_0 z_0) =
  (s(2, 3), s(0, 5))$ satisfies $2, 3, 0 \in U_0$, $5 \notin U_0$, and makes
  `erratumSevenG₁` minimally rigid (`isMinimallyRigidGraph_erratumSevenG₁`), while $s(2, 3)$ is
  a bridge in $H|_{U_0}$ (`isBridge_induce_erratumSevenH_U₀`).
- At selection step $i = 1$ on $U_1 = \{0, 1, 2\}$, the swap $(u_1 v_1, w_1 z_1) =
  (s(0, 1), s(0, 4))$ satisfies $0, 1, 0 \in U_1$, $4 \notin U_1$, and makes
  `erratumSevenG₂` minimally rigid (`isMinimallyRigidGraph_erratumSevenG₂`), while $s(0, 1)$
  lies on the cycle $\{0, 1, 2\}$ (`not_isBridge_erratumSevenH_01`), terminating selection at
  $K = 2$.
- Since $z_1 = 4 \in U_0 \setminus U_1$, the backward replay of `article.tex` L794–798 applies
  swap $1$ ($\sigma(0) = 1$) followed by swap $0$ ($\sigma(1) = 0$), yielding `erratumSevenGBad`
  (`erratumSeven_swap_identities`). Because `erratumSevenGBad` contains $K_4$ on $\{0, 1, 2, 3\}$
  (6 edges on 4 vertices, violating 2D sparsity $2\cdot 4 - 3 = 5$), it is neither rigid nor
  minimally rigid in $\mathbb{R}^2$ (`not_isRigidGraph_erratumSevenGBad`,
  `not_isMinimallyRigidGraph_erratumSevenGBad`).

#### Verified Repair (`Papers/arxiv-2207.03310/Decomposition.lean`)

`exists_isConicDecomposition_connected_pred` proves Lemma 4.13 unconditionally by maintaining a
cut-chain invariant (`CutChain`): if a terminal cross-cut swap lands inside $U_0$, `CutChain.liftSwap`
lifts the preceding chain to the updated decomposition $(G', H')$ (showing via `span_swapEdge_eq_span`
that earlier cut rows remain outside the updated Euclidean rigidity span) and `CutChain.solve`
recomputes a fresh crossing swap from Lemma 4.12 against the current minimally rigid graph $G'$
until an edge exits $U_0$.

---

### 2. Verbatim Minimal-Rigidity Equivalence in Conjecture 2 (`article.tex` L872–876)

#### Note

Immediately after reviewing Asimow–Roth's Euclidean theorems (infinitesimal rigidity implies
rigidity, and both coincide for generic frameworks; `article.tex` L866), Section 5 states:

- Conjecture 1 (L867–871): *"If $(\Gamma, p)$ is minimally rigid, then $(\Gamma, p)$ is rigid."*
- Conjecture 2 (L872–876): *"Let $(\Gamma, p)$ be a generic conic framework. $(\Gamma, p)$ is
  minimally rigid if and only if $(\Gamma, p)$ is rigid."*

Under framework-level minimal infinitesimal rigidity (`IsMinimallyInfinitesimallyRigid`, meaning
infinitesimally rigid and losing infinitesimal rigidity upon deletion of any single arc; note also
that Section 2.3 defined *infinitesimally rigid* rather than framework-level *minimally rigid*),
the reverse direction of Conjecture 2 fails for any generic rigid conic framework that has a
redundant arc.

#### Counterexample (`Papers/arxiv-2207.03310/Unidimensional.lean`)

In dimension $d = 1$ on $V = \mathrm{Fin}\ 3$, `not_genericConicMinimalRigidityIffConjecture_fin_three_one`
takes $\Gamma$ to be the complete loopless digraph `(⊤ : Digraph (Fin 3)).loopless` (6 arcs,
whereas $S(3, 1) = 4$) and any generic 1D configuration $p$:

- After sorting the three distinct spatial coordinates $x_{\sigma(0)} < x_{\sigma(1)} <
  x_{\sigma(2)}$, deleting the arc $(\sigma(0), \sigma(2))$ leaves both $G_+$ and $G_-$
  connected, so the proper sub-digraph remains infinitesimally rigid (`isConicInfinitesimallyRigid_one_iff_connected`).
- By `conicInfinitesimalRigidityConjecture_one`, $(\Gamma, p)$ is continuously rigid (`IsConicRigid`),
  contradicting minimal infinitesimal rigidity.

#### Verified Reformulation (`Papers/arxiv-2207.03310/Unidimensional.lean`)

Both the verbatim statements (`ConicMinimalRigidityConjecture`, `GenericConicMinimalRigidityIffConjecture`)
and the intended Asimow–Roth infinitesimal-rigidity statements (`ConicInfinitesimalRigidityConjecture`,
`GenericConicInfinitesimalRigidityIffConjecture`) are formalized. In dimension $d = 1$,
`conicMinimalRigidityConjecture_one`, `conicInfinitesimalRigidityConjecture_one`, and
`genericConicInfinitesimalRigidityIffConjecture_one` hold unconditionally for all finite vertex types.

## Source & Attribution

- **Title**: *Conic Frameworks Infinitesimal Rigidity*
- **Author(s)**: Colin Cros, Pierre-Olivier Amblard, Christophe Prieur, Jean-François Da Rocha
- **Copyright**: Copyright © 2022 Colin Cros, Pierre-Olivier Amblard, Christophe Prieur, Jean-François Da Rocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03310 (`arXiv:2207.03310v1`, `arXiv:2207.03310`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, example, and counterexample in `Papers.arxiv_2207_03310` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or `sorry`s.
- **Compiled source coverage**: All 11 compiled definitions, all 3 main theorems (Theorems 3.1, 4.1, and 4.2), all 10 lemmas (Section 4.2 Lemmas 4.3–4.6, Section 4.3 Lemmas 4.9–4.13, Appendix Lemma A.1, Appendix A.2), Implications I.1 and I.2, and the concrete examples of Sections 2.2, 3, 4.1, and 4.3 are formalized in `namespace Papers.arxiv_2207_03310` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Section 5 conjectures (general $d$)**: Conjectures 1 and 2 (left open in the paper for $d \ge 2$) are formalized as `Prop` predicates (`ConicMinimalRigidityConjecture`, `ConicInfinitesimalRigidityConjecture`, `GenericConicMinimalRigidityIffConjecture`, and `GenericConicInfinitesimalRigidityIffConjecture`). All intended and verbatim $d = 1$ positive claims are proved unconditionally (`conicMinimalRigidityConjecture_one`, `conicInfinitesimalRigidityConjecture_one`, `genericConicInfinitesimalRigidityIffConjecture_one`), whereas the verbatim minimal-rigidity phrasing of Conjecture 2 has a counterexample formalized in $d = 1$ on overconstrained digraphs (`not_genericConicMinimalRigidityIffConjecture_fin_three_one`).
- **Formalization notes & figure sources**: Two statement/proof discrepancies found in `arXiv:2207.03310v1` (the backward pre-selected swap step in the proof of Lemma 4.13 at `article.tex` L794–798, and the verbatim minimal-vs-continuous equivalence in Conjecture 2 at `article.tex` L872–876) are documented with compiling counterexamples and verified repairs in `## Formalization Notes`. Because the `fig/*.pgf` diagram files referenced by `\input` in `article.tex` are absent from the arXiv source tarball, the concrete graphs and realizations in `Unidimensional.lean` and `DecompositionExamples.lean` directly match the prose descriptions and equations in Sections 2.2, 3, 4.1, and 4.3.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2207.03310.lean](Papers/arxiv_2207_03310/) | Root export importing all 11 modules below |
| [Defs.lean](Papers/arxiv_2207_03310/Defs.lean) | Section 2: `ConicFramework`, `pseudoRange`, `AreConicCongruent`, `IsConicMotion`, `IsConicFlexing`, `IsConicRigid`, smooth differentiation, `conicRigidityMatrix`, `IsAdmissibleConicVelocity`, `IsTrivialConicVelocity` |
| [InfinitesimalRigidity.lean](Papers/arxiv_2207_03310/InfinitesimalRigidity.lean) | Section 2.3: $S_e(n, d)$, $S(n, d)$, `euclideanRigidityMatrix`, rank bound, `IsConicInfinitesimallyRigid` equivalences, `IsGenericConicConfig` |
| [ConicGraph.lean](Papers/arxiv_2207_03310/ConicGraph.lean) | Sections 4.1 & 4.3: `ConicGraph`, `AreConicEquivalent`, `ConicGraph.ofUnion`, `IsConicDecomposition`, `IsRigidIn`, `IsIndependentIn`, `IsMinimallyRigidIn` |
| [Unidimensional.lean](Papers/arxiv_2207_03310/Unidimensional.lean) | Sections 2.2, 3 & 5: planar hyperbolic/elliptical/rigid examples, Theorem 3.1, 1D non-genericity witness, Conjectures 1 & 2 and $d = 1$ resolution |
| [FieldExtension.lean](Papers/arxiv_2207_03310/FieldExtension.lean) | Section 4.2 & Appendix A.1: multi-quadratic field extensions (Lemma A.1), square-independence for $d \ge 2$, $\mathbb{L}(E)$ and natural basis (Lemma 4.3), generic nullity (Lemma 4.4) |
| [MultidimensionalRank.lean](Papers/arxiv_2207_03310/MultidimensionalRank.lean) | Section 4.2 & Appendix A.2: generic rank maximality (Lemma 4.5), conic-equivalence rank invariance (Lemma 4.6), Theorem 4.1, algebraic invertibility (Lemma 4.9) |
| [Independence.lean](Papers/arxiv_2207_03310/Independence.lean) | Section 4.3: forest incidence independence, Lemma 4.10, Implication I.1, minimally rigid Euclidean subgraph extraction (Lemma 4.11) |
| [EdgeSwap.lean](Papers/arxiv_2207_03310/EdgeSwap.lean) | Section 4.3: `swapEdge`, decomposition preservation, cross-cut generating-edge swaps (Lemma 4.12) |
| [Decomposition.lean](Papers/arxiv_2207_03310/Decomposition.lean) | Section 4.3: component-reducing cut-chain swap repair and Lemma 4.13 |
| [Theorem42.lean](Papers/arxiv_2207_03310/Theorem42.lean) | Section 4.3: minimal sub-conic reduction, Implication I.2, and Theorem 4.2 |
| [DecompositionExamples.lean](Papers/arxiv_2207_03310/DecompositionExamples.lean) | Sections 4.1 & 4.3: 5-vertex decompositions $(G_1, H_1), (G_2, H_2), (G_3, H_3)$, edge swap $G_2 \mapsto G_1$, and 7-vertex Lemma 4.13 proof counterexample |

## Main Source-to-Lean Correspondence

| Paper Item (`article.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2207_03310`) | Module |
|:--- |:--- |:--- |
| Conic framework & pseudo-range (Def. 2.1, Eq. 1.1) | `ConicFramework`, `pseudoRange`, `norm_sub_eq_half_add_pseudoRange`, `bias_sub_eq_half_sub_pseudoRange` | `Defs` |
| Congruence, motion, flexing, rigidity (Def. 2.2–2.5) | `AreConicCongruent`, `IsConicMotion`, `IsConicFlexing`, `IsConicRigid`, `arc_infinitesimal_constraint_of_hasDerivAt` | `Defs` |
| Conic rigidity matrix & rank bound (Eqs. 2.10, 2.20, Def. 2.6–2.9) | `conicRigidityMatrix`, `rank_conicRigidityMatrix_le_conicMaxRank`, `IsConicInfinitesimallyRigid`, `isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial`, `IsGenericConicConfig` | `InfinitesimalRigidity` |
| Planar examples $\Gamma_1, \Gamma_2, \Gamma_3$ (Sec. 2.2, Eq. 2.19) | `not_isConicRigid_hyperbolicExampleDigraph`, `not_isConicRigid_ellipticalExampleDigraph`, `isConicInfinitesimallyRigid_rigidExampleDigraph`, `isConicRigid_rigidExampleDigraph`, `rigid_example_locus` | `Unidimensional` |
| Theorem 3.1 (1D conic rigidity) & 1D non-genericity | `isConicInfinitesimallyRigid_one_iff_connected`, `exists_generic_one_rigid_and_not_rigid` | `Unidimensional` |
| Theorem 4.1 ($d \ge 2$ conic graph dichotomy) | `multidimensional_conic_rigidity_dichotomy`, `rank_conicRigidityMatrix_eq_of_toConicGraph_eq`, `ConicGraph.isRigidIn_iff_exists` | `MultidimensionalRank` |
| Lemma A.1 & Lemma 4.3 ($\mathbb{L}(E)$ field extension) | `isField_adjoin_and_finrank_eq_two_pow`, `conicFuncSpace`, `conicNaturalBasis`, `isField_conicFuncSpace`, `finrank_conicFuncSpace_eq_two_pow` | `FieldExtension` |
| Lemma 4.4 (generic nullity in $\mathbb{L}(E)$) | `eq_zero_of_apply_generic_eq_zero`, `evalConicFuncSpace_injective` | `FieldExtension` |
| Lemmas 4.5 & 4.6 (generic max rank & equivalence invariance) | `rank_conicRigidityMatrix_le_of_isGenericConicConfig`, `rank_conicRigidityMatrix_eq_of_areConicEquivalent` | `MultidimensionalRank` |
| Lemma 4.9 / Appendix A.2 ($D(H, p) + A(p)$ invertibility) | `det_diag_dist_add_ne_zero_of_disjoint`, `isUnit_diag_dist_add_of_disjoint` | `MultidimensionalRank` |
| Lemma 4.10 & Implication I.1 | `isIndependentIn_ofUnion_of_isRigidityIndep_of_isAcyclic`, `isRigidIn_ofUnion_of_isRigidGraph_of_connected` | `Independence` |
| Lemma 4.11 (minimally rigid Euclidean subgraph) | `exists_isConicDecomposition_isMinimallyRigidGraph` | `Independence` |
| Lemma 4.12 (cross-cut edge swap) | `exists_swap_isMinimallyRigidGraph` | `EdgeSwap` |
| Lemma 4.13 (component-count reduction) | `exists_isConicDecomposition_connected_pred` | `Decomposition` |
| Implication I.2 & Theorem 4.2 (conic decomposition) | `exists_isSubconicOf_isMinimallyRigidIn`, `exists_isConicDecomposition_of_isRigidIn`, `isRigidIn_iff_exists_isConicDecomposition` | `Theorem42` |
| 5-vertex decompositions $(G_1, H_1), (G_2, H_2), (G_3, H_3)$ | `isConicDecomposition_exampleFive_{one,two,three}`, `isMinimallyRigidGraph_exampleFiveG₁`, `isTree_exampleFiveH₁`, `isMinimallyRigidGraph_exampleFiveG₂`, `not_connected_exampleFiveH₂`, `not_isRigidGraph_exampleFiveG₃`, `swapEdge_exampleFiveG₂_eq_exampleFiveG₁` | `DecompositionExamples` |
| Section 5 conjectures ($d = 1$ proofs) | `conicMinimalRigidityConjecture_one`, `conicInfinitesimalRigidityConjecture_one`, `genericConicInfinitesimalRigidityIffConjecture_one` | `Unidimensional` |
