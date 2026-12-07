# On the Effect of Data Dimensionality on Eigenvector Centrality (`arXiv:2201.12034v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gregory J. Clark, Felipe Thomaz, and Andrew Stephen, *"On the Effect of Data Dimensionality on Eigenvector Centrality"* (`arXiv:2201.12034v1`, submitted 28 January 2022).

## Formalization Notes

The notes below record five discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2201.12034v1`, submitted 28 January 2022) of Clark, Thomaz, and Stephen, *"On the Effect of Data Dimensionality on Eigenvector Centrality"*, together with their compiling Lean 4 counterexamples and amended statements.

1. **Equality converse in hypergraph independent-set bound (`main.tex` Section 3, Theorem 3, lines 249–256 and proof lines 280–281)**
   - **Source statement**: Theorem 3 asserts that for a `1`-independent set $S$ of a connected $k$-uniform hypergraph $H$, equality $\sum_{i \in S} y_i^k = 1/k$ holds *if and only if* $H$ is a $k$-cylinder ($k$-partite) having $S$ as one color class; the proof deduces this directly from the property that every hyperedge contains a unique vertex in $S$.
   - **Note**: Meeting $S$ in a single vertex per hyperedge implies that $S$ is a $1$-independent transversal, which for $k \ge 3$ does not force the remaining hyperedges on $V \setminus S$ to admit a $(k - 1)$-partition into color classes.
   - **Lean counterexample**: `Papers.arxiv_2201_12034.erratum_kCylinder_converse` in `Papers/arxiv_2201_12034/Preliminaries.lean` (backed by `Hypergraph.finFourThreeStar_attains_bound_and_not_isPartite` in `PaperLib/Combinatorics/Hypergraph/CliqueShadow.lean`) constructs a connected $3$-uniform hypergraph on `Fin 4` with edges `{0, 1, 2}`, `{0, 2, 3}`, and `{0, 1, 3}` and $1$-independent set $S = \{0\}$ attaining $\sum_{i \in S} y_i^3 = 1/3$, while `¬ H.IsPartite 3`.
   - **Formalized statement**: `Papers.arxiv_2201_12034.cioaba_hypergraph_eq_iff` (`Hypergraph.sum_pow_principalEigenvec_eq_inv_iff`) characterizes equality as `∀ e ∈ E(H), ∃! v : V, v ∈ e ∧ v ∈ S`, with `k`-cylinder sufficiency proved separately in `cioaba_hypergraph_eq_of_isKCylinder`.

2. **Index shift in the displayed union defining $B_t$ (`main.tex` Section 4, lines 300–302)**
   - **Source statement**: The displayed definition writes
     $$B_t = \{[c, \ell_1, \ell_2], [c, r_1, r_2]\} \cup \left(\bigcup_{i=1}^t \{[c, \ell_1, \ell_{i+1}], [r_1, r_2, r_{i+2}]\}\right).$$
   - **Note**: For $i = 1$, the term $[c, \ell_1, \ell_{i+1}]$ equals $[c, \ell_1, \ell_2]$, repeating the initial left-wing edge so that the union produces only $t$ left pleats $\ell_2, \dots, \ell_{t+1}$. However, the eigenequations (lines 323 and 330–336) and the analysis of $B_8$ require $t + 1$ left pleats $\ell_2, \dots, \ell_{t+2}$ (i.e., indexing `[c, \ell_1, \ell_{i+2}]` in the union over $1 \le i \le t$).
   - **Lean counterexample**: `Papers.arxiv_2201_12034.erratum_literalBowtie_eight` in `Papers/arxiv_2201_12034/BowtieErrata.lean` shows that under the literal $t$-left-pleat union (`literalBowtie 8`, which is connected and $3$-uniform), `(literalBowtie 8).umbralIndex 3 ≠ 1` and `(literalBowtie 8).shadowPrincipalVec .center < (literalBowtie 8).shadowPrincipalVec (.rightHub 0)`.
   - **Formalized statement**: `Papers.arxiv_2201_12034.bowtie` in `Papers/arxiv_2201_12034/BowtieConstruction.lean` uses $t + 1$ left pleats (`Fin (t + 1)`), recovering the paper's eigenequations (`bowtie_hypergraph_eigenequations`, `bowtie_shadow_eigenequations`) and `(bowtie 8).umbralIndex 3 = 1` (`umbralIndex_bowtie_eight`).

3. **Rational threshold expression in the clique-shadow rank-1 lemma (`main.tex` Section 4, Lemma 5, line 374)**
   - **Source statement**: Lemma 5 states that the unique spectral rank-1 vertex of $\partial^* B_t$ is $c$ if and only if $t < (2\lambda - \lambda^2)/(\lambda + 1)$, or equivalently $\lambda > (t + 2 + \sqrt{t^2 + 12t + 4})/2$.
   - **Note**: The rational threshold $(2\lambda - \lambda^2)/(\lambda + 1)$ is negative for all $\lambda > 2$; the proof on line 410 derives the true condition $t < (\lambda^2 - 2\lambda)/(\lambda + 2)$, which is equivalent to the stated radical lower bound on $\lambda$.
   - **Lean counterexample**: `Papers.arxiv_2201_12034.erratum_shadowBound_wrong_expr` in `Papers/arxiv_2201_12034/BowtieErrata.lean` proves that for `bowtie 8`, `{.center}` is the unique spectral rank-1 vertex of `(bowtie 8).shadowPrincipalVec`, yet `(2 * lam - lam ^ 2) / (lam + 1) < 0 < 8`.
   - **Formalized statement**: `Papers.arxiv_2201_12034.shadowRankOne_bowtie_iff` in `Papers/arxiv_2201_12034/GeneralizedBowtie.lean` uses the derived threshold `(lam ^ 2 - 2 * lam) / (lam + 2)`.

4. **Edge list for $O_B$ and co-umbral mate property (`main.tex` Section 5, lines 496–509, Tables 1–2)**
   - **Source statement**: $O_R$ has edges $\{[t,p,q],[t,r,s],[b,q,r],[b,p,s],[u,p,q]\}$ and $O_B$ is written with edges $\{[t,p,r],[t,p,s],[b,p,q],[b,r,s],[u,p,q]\}$, and line 509 states that $O_R$ and $O_B$ are co-umbral mates ($\partial^* O_R = \partial^* O_B$).
   - **Note**: Under the literal edge list $O_B^{\mathrm{lit}}$, vertices $p$ and $r$ co-occur in $[t, p, r]$ (multiplicity $1$), whereas $p$ and $r$ share no hyperedge in $O_R$, so $\partial^* O_R \ne \partial^* O_B^{\mathrm{lit}}$. Replacing $[t, p, r]$ by $[t, q, r]$ (the image of $O_R$ under $t \leftrightarrow b$) produces $O_B^* = \{[t,q,r],[t,p,s],[b,p,q],[b,r,s],[u,p,q]\}$, which is a co-umbral mate of $O_R$ and matches the eigenvector entries and rankings in Tables 1 and 2.
   - **Lean counterexample**: `Papers.arxiv_2201_12034.not_areCoUmbralMates_octaRed_octaBlueLiteral` in `Papers/arxiv_2201_12034/ModifiedOctahedron.lean` proves `¬ Hypergraph.AreCoUmbralMates octaRed octaBlueLiteral`.
   - **Formalized statement**: `Papers.arxiv_2201_12034.areCoUmbralMates_octaRed_octaBlueSwapped` proves that `octaRed` and `octaBlueSwapped` are co-umbral mates with `umbralIndex = 2`, and opacity is also proved for `octaRed`, `octaBlueSwapped`, and `octaBlueLiteral` (`isOpaque_octaRed`, `isOpaque_octaBlueSwapped`, `isOpaque_octaBlueLiteral`).

5. **Supremum vs. maximum in $\Delta_k$ (`main.tex` Section 6, Theorem 8, line 631)**
   - **Source statement**: Theorem 8 defines $\Delta_k := \max_{H \in \mathcal{H}(k)} D(\hat y, \hat x)$ over all connected $k$-graphs and proves $\lim_{k \to \infty} \Delta_k = 1/2$.
   - **Note**: Because every finite connected $k$-uniform hypergraph ($k \ge 2$, $|V| \ge 2$) has strictly positive principal eigenvector entries on every vertex, $D(\hat y, \hat x) < 1/2$ holds strictly (`Hypergraph.chebyshevCentralityDist_lt_half`), whereas the supremum over finite connected $k$-graphs equals $1/2$ for every $k \ge 3$ (`chebyshevSup_eq_half`). Hence the maximum over $\mathcal{H}(k)$ is never attained.
   - **Lean counterexample**: `Papers.arxiv_2201_12034.erratum_chebyshevMax_not_attained` in `Papers/arxiv_2201_12034/HyperstarsAndWindmills.lean` proves `¬ ∃ m ∈ chebyshevDistSet k, IsGreatest (chebyshevDistSet k) m` for every `k ≥ 3`.
   - **Formalized statement**: `Papers.arxiv_2201_12034.chebyshevSup` defines $\Delta_k$ as `sSup (chebyshevDistSet k)`, yielding both `tendsto_chebyshevSup_atTop` ($\lim_{k \to \infty} \Delta_k = 1/2$) and `chebyshevSup_eq_half` ($\Delta_k = 1/2$ for all $k \ge 3$, which also settles the concluding Conjecture unconditionally in `chebyshevGapAsymptoticConjecture_holds`).

## Source & Attribution

- **Title**: *On the Effect of Data Dimensionality on Eigenvector Centrality*
- **Author(s)**: Gregory J. Clark, Felipe Thomaz, Andrew Stephen
- **Copyright**: Copyright © 2022 Gregory J. Clark, Felipe Thomaz, Andrew Stephen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12034 (`arXiv:2201.12034v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

Every formalized theorem, proposition, lemma, and counterexample in this project is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

The formalization covers all formalizable mathematical definitions, lemmas, theorems, tables, and conjectures from the compiled LaTeX source (`main.tex`, `arXiv:2201.12034v1`):

1. **Shared Hypergraph Spectral Infrastructure (`PaperLib.Combinatorics.Hypergraph.CliqueShadow`)**:
   Reusable definitions and theorems for the clique-shadow multigraph `∂* H` (`Hypergraph.cliqueShadow`), co-occurrence matrix `Hypergraph.cooccurrenceMatrix`, Cooper–Dutle principal eigenpairs (`Hypergraph.principalEigenvec`, `Hypergraph.existsUnique_principalEigenvec_of_isConnected`, `Hypergraph.isGreatest_eval_adjTensor_of_isConnected`), Perron eigenpairs of `∂* H` (`Hypergraph.shadowPrincipalVec`, `Hypergraph.shadowSpectralRadius`), spectral rankings and umbral index (`Hypergraph.spectralRank`, `Hypergraph.spectralRankSet`, `Hypergraph.IsOpaque`, `Hypergraph.umbralIndex`, `Hypergraph.AreCoUmbralMates`), Cioabă's independent-set centrality bounds (`SimpleGraph.sum_sq_perronVec_le_half`, `SimpleGraph.sum_sq_perronVec_eq_half_iff`, `Hypergraph.sum_pow_principalEigenvec_le_inv`, `Hypergraph.sum_pow_principalEigenvec_eq_inv_iff`, `Hypergraph.sum_pow_principalEigenvec_eq_inv_of_isPartite`), and the strict `< 1/2` Chebyshev centrality distance bound (`Hypergraph.chebyshevCentralityDist`, `Hypergraph.chebyshevCentralityDist_lt_half`).
2. **Sections 2–3 (`Papers.arxiv_2201_12034.Preliminaries`)**:
   The `ℓ_k`-unit sphere `normSphere`, multilinear form `polyForm`, Cooper–Dutle principal eigenpair and variational characterizations, eigenequation equivalence, clique-shadow link multiplicity correspondence, Cioabă's graph and hypergraph bounds, and a `Fin 4` counterexample refuting the literal `k`-cylinder converse for `k ≥ 3` (`erratum_kCylinder_converse`).
3. **Section 4 (`BowtieConstruction`, `GeneralizedBowtie`, `BowtieErrata`)**:
   The `t`-pleated generalized bowtie `3`-graph `bowtie t` (`B_t`), its symmetries and five-orbit eigenequations for both `B_t` and `∂* B_t`, exact spectral rank-1 characterizations (`bowtieRankOne_eq_rightHubs_iff`, `shadowRankOne_bowtie_iff`), the proof that `(bowtie 8).umbralIndex 3 = 1` (`umbralIndex_bowtie_eight`) and `(bowtie 8).IsOpaque 3` (`isOpaque_bowtie_eight`), the open conjecture `BowtieUmbralConjecture` for `t ≥ 8` (`Prop` predicate), and counterexamples for two literal statement discrepancies in `BowtieErrata`.
4. **Section 5 (`ModifiedOctahedron`)**:
   The modified octahedron `3`-graphs `octaRed` (`O_R`), `octaBlueLiteral` (`O_B^{\mathrm{lit}}`), and `octaBlueSwapped` (`O_B^*`), proving `not_areCoUmbralMates_octaRed_octaBlueLiteral`, `areCoUmbralMates_octaRed_octaBlueSwapped`, full eigenvector orderings and rank-set tables for `O_R`, `O_B^*`, and `∂* O_R`, `umbralIndex = 2` for both `O_R` and `O_B^*`, and opacity of all three hypergraphs.
5. **Section 6 (`HyperstarWindmill`, `WindmillAsymptotics`, `CliqueStar`, `HyperstarsAndWindmills`)**:
   The hyperstar `hyperstar η k` (`S(η, k)`) and windmill graph `windmillGraph η m` (`W(η, m)`), Estrada's closed-form Perron spectrum of `W(η, k - 1)`, convergence `chebyshevCentralityDist (hyperstar η k) k → 1 / 2 - 1 / k` as `η → ∞`, the repaired supremum `chebyshevSup k` (`Δ_k`) and `lim_{k → ∞} Δ_k = 1 / 2` (`tendsto_chebyshevSup_atTop`), the clique-star family `cliqueStar m η k` (`K_m^{(k)} ∪ S(η, k)`) proving `chebyshevSup k = 1 / 2` for every `k ≥ 3` (`chebyshevSup_eq_half`) and non-attainment of the maximum (`erratum_chebyshevMax_not_attained`), and an unconditional proof of the concluding conjecture `Δ_k = 1 / 2 + o(1)` (`chebyshevGapAsymptoticConjecture_holds`).

Five mathematical discrepancies found in the compiled source are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Source-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root paper export | [`Papers/arxiv_2201_12034.lean`](Papers/arxiv_2201_12034/) | Re-exports all paper modules under `Papers.arxiv_2201_12034` |
| Shared clique-shadow & Cioabă theory | `PaperLib.Combinatorics.Hypergraph.CliqueShadow` | `Hypergraph.cliqueShadow`, `Hypergraph.cooccurrenceMatrix`, `Hypergraph.IsOpaque`, `Hypergraph.umbralIndex`, `Hypergraph.AreCoUmbralMates`, `Hypergraph.sum_pow_principalEigenvec_le_inv`, `Hypergraph.chebyshevCentralityDist_lt_half` |
| Section 2 (Equation (1), Lemma 1, Definition 1, Remark 1) | [`Preliminaries.lean`](Papers/arxiv_2201_12034/Preliminaries.lean) | `normSphere`, `polyForm`, `cooperDutle_principalEigenpair`, `cooperDutle_variationalMax`, `eigenequation_iff`, `cliqueShadow_linkCount_eq_cooccurrenceMatrix` |
| Section 3 (Theorem 2, Theorem 3) | [`Preliminaries.lean`](Papers/arxiv_2201_12034/Preliminaries.lean) | `cioaba_graph_bound`, `cioaba_graph_eq_iff`, `cioaba_hypergraph_bound`, `cioaba_hypergraph_eq_iff`, `cioaba_hypergraph_eq_of_isKCylinder`, `erratum_kCylinder_converse` |
| Section 4 construction & eigenequations | [`BowtieConstruction.lean`](Papers/arxiv_2201_12034/BowtieConstruction.lean) | `BowtieVert`, `bowtie`, `bowtie_isUniform`, `bowtie_isConnected`, `bowtie_hypergraph_eigenequations`, `bowtie_shadow_eigenequations` |
| Section 4 (Lemma 4, Lemma 5, Theorem 6, Conjecture 1) | [`GeneralizedBowtie.lean`](Papers/arxiv_2201_12034/GeneralizedBowtie.lean) | `bowtieRankOne_eq_rightHubs_iff`, `shadowRankOne_bowtie_iff`, `umbralIndex_bowtie_eight`, `isOpaque_bowtie_eight`, `BowtieUmbralConjecture` |
| Section 4 literal-statement counterexamples | [`BowtieErrata.lean`](Papers/arxiv_2201_12034/BowtieErrata.lean) | `LiteralBowtieVert`, `literalBowtie`, `erratum_literalBowtie_eight`, `erratum_shadowBound_wrong_expr` |
| Section 5 (Definition 2, Theorem 7, Tables 1–2) | [`ModifiedOctahedron.lean`](Papers/arxiv_2201_12034/ModifiedOctahedron.lean) | `octaRed`, `octaBlueLiteral`, `octaBlueSwapped`, `not_areCoUmbralMates_octaRed_octaBlueLiteral`, `areCoUmbralMates_octaRed_octaBlueSwapped`, `umbralIndex_octaRed`, `isOpaque_octaRed`, `umbralIndex_octaBlueSwapped`, `isOpaque_octaBlueSwapped`, `isOpaque_octaBlueLiteral` |
| Section 6 (`S(η, k)` & `W(η, k - 1)`) | [`HyperstarWindmill.lean`](Papers/arxiv_2201_12034/HyperstarWindmill.lean) | `HyperstarVert`, `hyperstar`, `windmillGraph`, `hyperstar_center_principalEigenvec_pow`, `cliqueShadow_hyperstar_adj_iff`, `hyperstar_cooccurrenceMatrix_eq`, `chebyshevCentralityDist_congr` |
| Section 6 Estrada spectrum & `lim Δ_k = 1 / 2` | [`WindmillAsymptotics.lean`](Papers/arxiv_2201_12034/WindmillAsymptotics.lean) | `hyperstar_shadowSpectralRadius_eq`, `tendsto_hyperstar_chebyshevDist`, `chebyshevDistSet`, `chebyshevSup`, `chebyshevSup_le_half`, `half_sub_inv_le_chebyshevSup`, `tendsto_chebyshevSup_atTop` |
| Section 6 clique-star family `K_m^{(k)} ∪ S(η, k)` | [`CliqueStar.lean`](Papers/arxiv_2201_12034/CliqueStar.lean) | `CliqueStarVert`, `cliqueStar`, `cliqueStar_isUniform`, `cliqueStar_isConnected`, `cliqueStar_hypergraph_eigeneqs`, `cliqueStar_hub_principalEigenvec_pow_le` |
| Section 6 (Theorem 8 supremum & Conjecture 2) | [`HyperstarsAndWindmills.lean`](Papers/arxiv_2201_12034/HyperstarsAndWindmills.lean) | `tendsto_cliqueStar_hub_shadowPrincipalVec_sq`, `chebyshevSup_eq_half`, `erratum_chebyshevMax_not_attained`, `ChebyshevGapAsymptoticConjecture`, `chebyshevGapAsymptoticConjecture_holds` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2201_12034
```
