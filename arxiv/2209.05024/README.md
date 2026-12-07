# QUBO Formulations for NP-Hard Spanning Tree Problems (`arXiv:2209.05024v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Carvalho, *"QUBO formulations for NP-Hard spanning tree problems"* (`arXiv:2209.05024v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2209_05024`.

## Formalization Notes

The following formalization notes record two statement discrepancies identified in `paper.tex` (`arXiv:2209.05024v1`) during formal verification:

### 1. Section 5.3 Remainder Weight in $\mathcal{Z}_{d,i}$ (`paper.tex:309-311`, `357-360`)

- **Compiled statement**: In Section 5.3 (`paper.tex:309-311`), the bit-width sequence is defined by $M_0 = |V| - 1$ and $M_d = \lfloor \log_2(1 + M_{d-1}) \rfloor$ for $1 \le d \le D$, while the counter expression $\mathcal{Z}_{d,i}$ is written as
  $$\mathcal{Z}_{d,i} = \left(\sum_{j=0}^{M_d - 1} z_{d,i,j} 2^j\right) + z_{d,i,M_d}\left(M_{d-1} + 1 - 2^{M_d}\right),$$
  and Section 5.3 (`paper.tex:357-360`) states that minimizing $H_{MLST}$ with $\lambda_A > \lambda_B |V| > 0$ yields a valid minimum leaf spanning tree.
- **Note**: Because $M_d = \lfloor \log_2(1 + M_{d-1}) \rfloor$ encodes integers up to $B = 1 + M_{d-1}$ (which is needed for $d \ge 2$, since $\mathcal{B}_{d-1,i} \le 1 + M_{d-1}$, while at $d = 1$ we have $\mathcal{Z}_{1,i} = \deg(v) - 1 \le |V| - 2 < 1 + M_0$), the binary-remainder encoding for $[0, B]$ has remainder weight $B + 1 - 2^{\lfloor \log_2 B \rfloor} = M_{d-1} + 2 - 2^{M_d}$. Using $M_{d-1} + 1 - 2^{M_d}$ causes the highest-index bit weight to vanish whenever $M_{d-1} = 2^m - 1$. In particular, for $|V| = 4$ we have $M_0 = 3$ and $M_1 = \lfloor \log_2 4 \rfloor = 2$, so the remainder weight at $d = 1$ is $3 + 1 - 2^2 = 0$. Setting $z_{1,i,2} = 1$ with $z_{1,i,0} = z_{1,i,1} = 0$ keeps $\mathcal{Z}_{1,i} = 0$ while setting $\mathcal{B}_{1,i} = 1$, which propagates to $z_{2,i,0} = 1, z_{2,i,1} = 0$ and yields $(1 - z_{2,i,1})(1 - z_{2,i,0}) = 0$, falsely scoring leaf vertices (such as those at positions $2$ and $3$ in $K_{1,3}$) as non-leaves.
- **Counterexample**: Theorem `paperMlstHamiltonian_suboptimal_star_on_K4` in [MLST.lean](Papers/arxiv_2209_05024/MLST.lean) proves that on the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) with any $0 < \lambda_B$ and $\lambda_A > 4 \lambda_B$, the literal Hamiltonian `paperMlstHamiltonian` attains its global QUBO minimum $\lambda_B$ at the 3-leaf star $K_{1,3}$ (`k4StarVec`), strictly below the true minimum leaf count $2 \lambda_B$ attained by any spanning path $P_4$.
- **Formalization**: Replacing the remainder weight $M_{d-1} + 1 - 2^{M_d}$ by $M_{d-1} + 2 - 2^{M_d}$ (`mlstCounterWeight`) makes every bit weight strictly positive ($\ge 1$) for all $1 \le d \le D$ and $2 \le |V|$, and restores exact QUBO ground-state soundness and optimality for both MLST (`mlst_qubo_sound_and_optimal`) and Maximum Leaf Spanning Tree (`maxLeaf_qubo_sound_and_optimal`) under $\lambda_A > \lambda_B |V| > 0$.

### 2. Section 5.3 Upper Summation Index in $H_{Cst}^{(2)}$ (`paper.tex:345`)

- **Compiled statement**: In Section 5.3 (`paper.tex:345`), $H_{Cst}^{(2)}$ is printed as
  $$H_{Cst}^{(2)} = \lambda_A \sum_{u=1}^{|V|} \sum_{i=2}^{|V|} \left(x_{u, i} \cdot \sum_{j = i}^{|V|} y_{u, j}\right) + \lambda_A \sum_{v=1}^{|V|}\left(1 - x_{v, 1} - \sum_{i=1}^{|V|} y_{v, i}\right)^{2}.$$
- **Discrepancy & repair**: As stated in `paper.tex:244, 303`, the parent-position variables $y_{v, i}$ are defined only for $1 \le i \le |V| - 1$ (matching `paper.tex:275` in Section 5.2). In `spanningStructuralPenalty` ([TreePenalties.lean](Papers/arxiv_2209_05024/TreePenalties.lean)) and `mlstQuboMatrixWith` ([MLSTFormulation.lean](Papers/arxiv_2209_05024/MLSTFormulation.lean)), the upper summation limit on $y_{v, j}$ is indexed over `Fin (|V| - 1)`.

## Source & Attribution

- **Title**: *QUBO formulations for NP-Hard spanning tree problems*
- **Author(s)**: Ivan Carvalho
- **Copyright**: Copyright © 2022 Ivan Carvalho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05024 (`arXiv:2209.05024v1`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers every mathematical definition, variable-count formula, interaction-density bound, penalty threshold, and ground-state optimality equivalence in `paper.tex` (`arXiv:2209.05024v1`) on canonical `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.SpanningTree`, `UnitCommitment.IsBinaryVec`, and `Optimization.Qubo.quboObj` carriers:

1. **QUBO–Ising Correspondence & Bounded-Integer Binary Encodings (Section 2, 5.2, 5.3)**:
   - Exact equivalence between upper-triangular QUBO objectives, `Optimization.Qubo.quboObj`, and Ising spin Hamiltonians under the affine bijection $\sigma_i = 2 x_i - 1$ (`quboIsingSpinEquiv`, `quboObj_isingSpinToQubo_eq_isingObj_add_const`, `isQUBOMinSol_iff_isingMin`).
   - Exact binary-remainder representation $\mathcal{Z} = \sum_{j=0}^{M-1} 2^j z_j + (B + 1 - 2^M) z_M$ (`M = \lfloor \log_2 B \rfloor`) for integers in $[0, B]$ (`boundedBinaryVal_nonneg`, `boundedBinaryVal_le`, `boundedBinaryVal_eq_zero_iff`, `exists_isBinaryVec_boundedBinaryVal_eq`).
2. **Permutation + Parent-Position Tree Encoding (Sections 4–5)**:
   - Characterization of zero-penalty binary matrices `(x_{v, i}, y_{v, j})` as valid rooted tree orderings (`kmstStructuralPenalty_eq_zero_iff`, `spanningStructuralPenalty_eq_zero_iff`) with an integer quantization gap $\ge 1$ on all invalid binary vectors (`one_le_kmstStructuralPenalty_of_not`, `one_le_spanningStructuralPenalty_of_not`).
   - Graph-theoretic correspondence between `RootedTreeOrdering V k` and `k`-vertex tree subgraphs (`isKTreeSubgraph_orderingTree`, `isTree_orderingTree_of_card`, `exists_validTreeWitness_of_isKTreeSubgraph`), vertex-degree identities (`degree_orderingTree_pos`, `isLeaf_orderingTree_last`), and nonnegative-weight leaf pruning (`exists_kTreeSubgraph_le_of_connected`).
3. **`k`-Minimum Spanning Tree QUBO Formulation (Section 5.1)**:
   - Exact variable count `2|V|k - |V|` (`card_kmstVar`), quadratic QUBO matrix representation (`kmstHamiltonian_eq_quboObj`), interaction bound $\le 4(|V|^2 k + |V|k^2)$ (`card_kmstQuboMatrix_offDiag_ne_zero_le`), penalty threshold $\lambda_A > \lambda_B |V| W_{\max} > 0$, and exact ground-state soundness and optimality (`kmst_qubo_sound_and_optimal`).
4. **Degree-Constrained Minimum Spanning Tree QUBO Formulation (Section 5.2)**:
   - Exact variable count $2|V|^2 + |V|\lfloor \log_2 \Delta \rfloor - (\lfloor \log_2 \Delta \rfloor + 1)$ (`card_dcmstVar`), degree-counter slack characterization (`degree_le_of_dcmstDegreePenalty_eq_zero`, `exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero_iff`), quadratic QUBO matrix representation (`dcmstHamiltonian_eq_quboObj`), interaction bound $\le 12|V|^3$ (`card_offDiag_dcmstQuboMatrix_le_of_le_card`), and exact ground-state soundness and optimality (`dcmst_qubo_sound_and_optimal`).
5. **Minimum and Maximum Leaf Spanning Tree QUBO Formulations (Section 5.3)**:
   - Iterated-logarithm depth `D` reaching $M_D = 1$, slack per position $L = \sum_{d=1}^D (1 + M_d) \le 2|V|$ (`mlstSlackPerPos_le`), exact variable count $2|V|^2 - |V| + L|V| - L$ (`card_mlstVar`), interaction bound $\le 16|V|^3$ (`mlstQuboMatrix_interaction_card_le`), and exact QUBO ground-state soundness and optimality `↔` characterizations for both MLST (`mlst_qubo_sound_and_optimal`) and MaxLeaf (`maxLeaf_qubo_sound_and_optimal`) under $\lambda_A > \lambda_B |V| > 0$ using the sharp remainder weight $M_{d-1} + 2 - 2^{M_d}$ (see `## Formalization Notes`), together with ground-state existence (`exists_isQUBOMinSol_mlst`, `exists_isQUBOMinSol_maxLeaf`) and a joint $K_4$ witness (`mlst_and_maxLeaf_concrete_witness`).

## Module Map

- [Papers/arxiv_2209_05024/QuboIsing.lean](Papers/arxiv_2209_05024/QuboIsing.lean) — Section 2 QUBO–Ising equivalence and bounded-integer binary encodings.
- [Papers/arxiv_2209_05024/TreePenalties.lean](Papers/arxiv_2209_05024/TreePenalties.lean) — Sections 4–5 rooted tree ordering encoding and quadratic structural penalties.
- [Papers/arxiv_2209_05024/TreeCorrespondence.lean](Papers/arxiv_2209_05024/TreeCorrespondence.lean) — Sections 4–5 tree bijection, degree formula, last-position leaf property, and `k`-tree pruning.
- [Papers/arxiv_2209_05024/KMST.lean](Papers/arxiv_2209_05024/KMST.lean) — Section 5.1 `k`-Minimum Spanning Tree QUBO formulation and optimality.
- [Papers/arxiv_2209_05024/DCMST.lean](Papers/arxiv_2209_05024/DCMST.lean) — Section 5.2 Degree-Constrained Minimum Spanning Tree QUBO formulation and optimality.
- [Papers/arxiv_2209_05024/MLSTFormulation.lean](Papers/arxiv_2209_05024/MLSTFormulation.lean) — Section 5.3 MLST/MaxLeaf variable layout, iterated-logarithm counters, QUBO matrices, and $\mathcal{O}(|V|^3)$ sparsity.
- [Papers/arxiv_2209_05024/MLST.lean](Papers/arxiv_2209_05024/MLST.lean) — Section 5.3 MLST/MaxLeaf QUBO optimality and `K_4` counterexample for the literal remainder weight.
- `## Formalization Notes` — formalization notes and counterexample for Section 5.3.
