# A constrained Shannon-Fano entropy coder for image storage in synthetic DNA (`arXiv:2203.09988v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xavier Pic and Marc Antonini, *A constrained Shannon-Fano entropy coder for image storage in synthetic DNA* (`arXiv:2203.09988v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Xavier Pic and Marc Antonini, *A constrained Shannon-Fano entropy coder for image storage in synthetic DNA* (`arXiv:2203.09988v1`).

### 1. Boundary inequality in Proposition 1 (`algorithm.tex`, line 96)

- **Compiled location**: `algorithm.tex`, lines 91–100 (Proposition 1, Equation (7)).
- **Statement in preprint**: With the coding tree rooted at depth $1$ (`algorithm.tex`, line 18, and Figure 2) so that a homopolymer subsection $\omega_h$ spanning node depths $d_i$ to $d_j$ has length $l(\omega_h) = d_j - d_i$ (`algorithm.tex`, line 102), Proposition 1 states that there exists a unique $k \in \mathbf{N}$ such that
  $$k \times max_{hl} < d_i < (k + 1) \times max_{hl}, \qquad k \times max_{hl} < d_j \le (k + 1) \times max_{hl}.$$
- **Note**: At any constrained depth $m = k \times max_{hl}$ ($k \ge 1$), the Goldman transcoding table ensures that the $m$-th nucleotide (leaving depth $m$) differs from the $(m-1)$-th nucleotide (entering depth $m$), preventing any homopolymer from crossing depth $m$. However, a homopolymer subsection can begin *at* depth $d_i = k \times max_{hl}$ (immediately after the constrained transition) and run for up to $max_{hl}$ steps up to $d_j = (k + 1) \times max_{hl}$. In that case, $d_i = k \times max_{hl}$ violates the strict left inequality $k \times max_{hl} < d_i$ for every $k \in \mathbf{N}$.
- **Compiling counterexamples (`Papers/arxiv_2203_09988/HomopolymerBound.lean`)**:
  - `Papers.arxiv_2203_09988.proposition1_strict_left_counterexample`: for $max_{hl} = 3$ and initial nucleotide `A`, the valid branch-index path `[0, 0, 0, 1, 1, 0]` transcodes to `[A, A, T, T, T, A]`, containing the maximal homopolymer `[T, T, T]` of length $3 = max_{hl}$ spanning depths $d_i = 3$ to $d_j = 6$.
  - `Papers.arxiv_2203_09988.sfcCoder_proposition1_strict_left_counterexample`: on the strictly decreasing $17$-symbol frequency table `counterexampleItems` with $max_{hl} = 3$ and initial nucleotide `A`, Algorithm 1 (`sfc`) assigns symbol `12` the codeword `[G, G, C, C, C]`, whose maximal homopolymer `[C, C, C]` of length $3 = max_{hl}$ spans depths $d_i = 3$ to $d_j = 6$. For $d_i = 3$ and $d_j = 6$, no $k \in \mathbb{N}$ satisfies $k \cdot 3 < 3$.
- **Formalization**: Replacing the strict lower bound on $d_i$ with a non-strict bound yields the true statement proved in `Papers.arxiv_2203_09988.sfcCoder_homopolymer_interval` and `Papers.arxiv_2203_09988.sfc_homopolymer_interval`:
  $$\exists! k \in \mathbb{N},\quad k \times max_{hl} \le d_i < (k + 1) \times max_{hl} \;\wedge\; k \times max_{hl} < d_j \le (k + 1) \times max_{hl},$$
  which still implies the intended run-length bound $l(\omega_h) = d_j - d_i \le max_{hl}$ (`Papers.arxiv_2203_09988.sfcCoder_homopolymer_length_le`).

## Source & Attribution

- **Title**: *A constrained Shannon-Fano entropy coder for image storage in synthetic DNA*
- **Author(s)**: Xavier Pic, Marc Antonini
- **Copyright**: Copyright © 2022 Xavier Pic, Marc Antonini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09988 (`arXiv:2203.09988v1`); arXiv eess.IV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, algorithms, information-theoretic bounds, and propositions in the compiled source of `arXiv:2203.09988v1` under standard Lean axioms:

- **Information-theoretic and Huffman/Goldman bounds (`huffman.tex`, Equations (1)–(6))**:
  - Expected codeword length `InformationTheory.expectedCodeLength` and base-`b` Shannon entropy `InformationTheory.pmfEntropyBase`.
  - Existence and optimality of `b`-ary prefix-free (Huffman) codes (`exists_isOptimalPrefixFreeCode`), Shannon's source coding bounds $H_b(X) \le L(C_b) < H_b(X) + 1$ (`isOptimalPrefixFreeCode_shannon_bounds`), and quaternary Huffman optimality $\forall C \in Ce_4,\, H_4(X) \le L(C_{H4}) \le L(C)$ (`quaternary_huffman_lower_bound`).
  - Goldman rotating transcoder over $\{A, C, G, T\}$ (`goldmanStep`, `goldmanTranscode`, `goldmanCoder`), prefix-freeness (`goldmanCoder_isPrefixFreeCode`), absence of adjacent identical nucleotides (`goldmanCoder_no_homopolymer`, `goldmanStreamEncode_no_homopolymer`), and the expected-length inequality $H_4(X) \le H_3(X) \le L(C_G)$ (`goldmanCoder_entropy_bounds`).
- **Constrained Shannon-Fano DNA coder (`algorithm.tex`, Algorithms 1 and 2, Tables 2–3)**:
  - Depth-constrained recursive Shannon-Fano tree construction (`sfc`, `sfcAux`, `balancedPartition`) branching with arity $3$ at depths $d \equiv 0 \pmod{max_{hl}}$ and arity $4$ otherwise, followed by position-dependent Goldman / quaternary transcoding (`sfcTranscode`, `sfcCoder`).
  - Prefix-freeness (`sfcCoder_isPrefixFreeCode`), unique decodability (`sfcCoder_isUniquelyDecodableCode`), and the lower bound $H_4(X) \le L(C_{H4}) \le L(C_{\mathrm{SFC}})$ (`sfcCoder_lower_bound`).
- **Homopolymer run-length bound (`algorithm.tex`, Proposition 1)**:
  - Repaired interval localization (`sfcCoder_homopolymer_interval`) proving that every homopolymer subsection spanning coding-tree depths $d_i$ to $d_j$ lies in a unique interval $k \cdot max_{hl} \le d_i < (k + 1) \cdot max_{hl}$ and $k \cdot max_{hl} < d_j \le (k + 1) \cdot max_{hl}$, yielding the maximum homopolymer run-length bound $d_j - d_i \le max_{hl}$ (`sfcCoder_homopolymer_length_le`).
  - Section 4 of the paper (`experiments.tex`) reports empirical simulations on Gaussian and Kodak image datasets and contains no mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2203_09988` | Root module re-exporting all three formalization modules. |
| `Papers.arxiv_2203_09988.ConstrainedSfc` | `Nucleotide` alphabet, quaternary and Goldman transcoding tables, `sfc` / `sfcAux` tree builder, and prefix-freeness / unique decodability of `sfcCoder`. |
| `Papers.arxiv_2203_09988.EntropyBounds` | Base monotonicity of Shannon entropy, optimal prefix-free (Huffman) code bounds, Goldman coder bounds, and lower bounds for `sfcCoder`. |
| `Papers.arxiv_2203_09988.HomopolymerBound` | Amended Proposition 1 (`sfcCoder_homopolymer_interval`), run-length corollary (`sfcCoder_homopolymer_length_le`), and compiling counterexamples to the strict left inequality. |
