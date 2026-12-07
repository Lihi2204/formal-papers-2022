# Hypergraphs with Polynomial Representation: Introducing $r$-splits

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of François Pitois, Mohammed Haddad, Hamida Seba, and Olivier Togni,
*Hypergraphs with Polynomial Representation: Introducing $r$-splits* (`arXiv:2212.13822v3`;
published in *Discrete Mathematics & Theoretical Computer Science*, vol. 25:3, special issue
ICGT'22, `dmtcs:10751`, DOI `10.46298/dmtcs.10751`).

## Scope & Conventions

This formalization covers all definitions, examples, observations, lemmas, corollaries, and
theorems in Sections 1–4 of the compiled paper (`arXiv:2212.13822v3`), proved completely with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalization conventions:
* Standing finiteness and nonemptiness hypotheses on the vertex set $V = [n]$ ($n \ge 1$) are
  made explicit via `[Finite V]` / `[Fintype V]` and `[Nonempty V]` where required (in
  particular, `2 * (r + 1) * n ^ r + 2 * |H|` and Theorem 2 require `[Nonempty V]`, while
  unrestricted exact binomial bounds are also provided for all finite `V`).
* In Section 4.2, the $\Omega(n^r)$ lower-bound family and Theorem 3 are proved for all
  $n \ge 2r + 2$ using the padded modular hypergraph
  `Papers.arxiv_2212_13822.lowerBoundHypergraph`, together with the exact identity
  $|H_k| = (r + 1)^{-r} n^r$ when $n = k(r + 1)$.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2212_13822.RSplits` | Section 1.1 | `Papers.arxiv_2212_13822.IsRSplit`, `Papers.arxiv_2212_13822.IsTrivialCut`, `Papers.arxiv_2212_13822.IsRankConnected`, `Papers.arxiv_2212_13822.cutRank_union_add_inter_le_splits`, `Papers.arxiv_2212_13822.IsRankConnected.isRSplit_union`, `Papers.arxiv_2212_13822.exampleSplitGraph` |
| `Papers.arxiv_2212_13822.ClosureSystem` | Section 1.2 & Section 3 defs | `Papers.arxiv_2212_13822.IsKr`, `Papers.arxiv_2212_13822.rClosure`, `Papers.arxiv_2212_13822.IsRClosed`, `Papers.arxiv_2212_13822.IsKrCirc`, `Papers.arxiv_2212_13822.rCircClosure`, `Papers.arxiv_2212_13822.IsROrthogonal`, `Papers.arxiv_2212_13822.IsRCrossFree`, `Papers.arxiv_2212_13822.example2Hypergraph` |
| `Papers.arxiv_2212_13822.PolynomialRep` | Section 2 | `Papers.arxiv_2212_13822.rSplitHypergraph`, `Papers.arxiv_2212_13822.phiMap`, `Papers.arxiv_2212_13822.essentialSubhypergraph`, `Papers.arxiv_2212_13822.IsKr.exists_rClosure_eq_and_size_le`, `Papers.arxiv_2212_13822.exists_poly_rep_rSplitHypergraph` (Theorem 1) |
| `Papers.arxiv_2212_13822.Orthogonality` | Section 3 | `Papers.arxiv_2212_13822.rCircClosure_trivialOn_univ`, `Papers.arxiv_2212_13822.rCircClosure_pair`, `Papers.arxiv_2212_13822.isSubhypergraph_rCircClosure_rClosure`, `Papers.arxiv_2212_13822.isROrthogonal_iff_four_imp`, `Papers.arxiv_2212_13822.isROrthogonal_iff_sdiff_and_compl`, `Papers.arxiv_2212_13822.isROrthogonal_one_iff`, `Papers.arxiv_2212_13822.IsROrthogonal.compl_cases` |
| `Papers.arxiv_2212_13822.Bounds` | Section 4 | `Papers.arxiv_2212_13822.rClosure_singleton`, `Papers.arxiv_2212_13822.isROrthogonal_iff_rClosure_pair_eq_union`, `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_eq`, `Papers.arxiv_2212_13822.IsRCrossFree.size_sdiff_rClosure_empty`, `Papers.arxiv_2212_13822.isRCrossFree_rClosure_iff`, `Papers.arxiv_2212_13822.exists_size_le_pow_of_isRCrossFree` (Theorem 2), `Papers.arxiv_2212_13822.lowerBoundHypergraph`, `Papers.arxiv_2212_13822.exists_isRCrossFree_isRClosed_omega_rep` (Theorem 3) |
| `Papers.arxiv_2212_13822` | Umbrella | Re-exports all five modules above |

## Main Results

1. **Theorem 1 (`Papers.arxiv_2212_13822.exists_poly_rep_rSplitHypergraph`)**: For every $r \ge 0$,
   there exists $C > 0$ ($C = 1$) such that for every finite $r$-rank connected graph $G$, the
   hypergraph $H_r(G)$ of all $r$-splits of $G$ satisfies $H_r(G) = \langle H \rangle_r$ for
   some subhypergraph $H$ with $|H| \le \binom{n}{r+1} \le n^{r+1}$.
2. **Characterization of $r$-Orthogonality (`Papers.arxiv_2212_13822.isROrthogonal_iff_sdiff_and_compl`,
   `Papers.arxiv_2212_13822.isROrthogonal_one_iff`)**: Two vertex sets $A, B \subseteq V$ satisfy
   $\langle \{A, B\} \rangle_r = \langle \{A, B\} \rangle_r^\circ$ if and only if they satisfy
   the four closure implications (equivalently, the symmetric set-difference and complement
   disjunctions), which specialize to classical non-crossing ($A \subseteq B \lor B \subseteq A
   \lor A \cap B = \emptyset \lor A \cup B = V$) when $r = 1$ and $|V| > 4$ (and fail on
   $|V| = 4$).
3. **Theorem 2 (`Papers.arxiv_2212_13822.exists_size_le_pow_of_isRCrossFree`)**: Every
   $r$-cross-free hypergraph $H$ on $n \ge 1$ vertices satisfies
   $|\langle H \rangle_r| \le 2(r + 1)n^r + 2|H|$ and
   $|H| \le (2r + 4) n^{r+1} = \mathcal{O}(n^{r+1})$.
4. **Theorem 3 (`Papers.arxiv_2212_13822.exists_isRCrossFree_isRClosed_omega_rep`)**: For every
   $r > 0$ and every sufficiently large $n$ ($n \ge 2r + 2$), there exists an $n$-vertex
   hypergraph $H$ that is both $r$-cross-free and $r$-closed ($\langle H \rangle_r = H$) such
   that every hypergraph $H'$ generating $H$ under $\langle \cdot \rangle_r$ has
   $|H'| = \Omega(n^r)$ hyperedges.

## Source & Attribution

* **Title**: Hypergraphs with Polynomial Representation: Introducing $r$-splits
* **Authors / Creators**: François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni
* **Copyright**: Copyright © 2022–2023 François Pitois, Mohammed Haddad, Hamida Seba, and
  Olivier Togni (retained under the Creative Commons Attribution 4.0 International license)
* **Source Preprint & Publication**: `arXiv:2212.13822` (`arXiv:2212.13822v3`), available at
  `https://arxiv.org/abs/2212.13822`; journal version in *Discrete Mathematics & Theoretical
  Computer Science*, vol. 25:3, special issue ICGT'22 (`dmtcs:10751`), DOI
  `https://doi.org/10.46298/dmtcs.10751`
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (full legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
* **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties of any kind (see Section 5 of `CC BY 4.0` at
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
* **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_13822.lean`
  and `Papers/arxiv_2212_13822/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2212.13822v3` by translating the definitions,
  statements, and proofs into Lean 4.
* **Non-Endorsement Notice**: Neither the original authors nor their affiliated institutions
  endorse or sponsor this adapted formalization.
