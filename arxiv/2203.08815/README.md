# QUBOs for Sorting Lists and Building Trees (`arXiv:2203.08815`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *QUBOs for Sorting Lists and Building Trees*
- **Author(s)**: Christian Bauckhage, Thore Gerlach, Nico Piatkowski
- **Copyright**: Copyright © 2022 Christian Bauckhage, Thore Gerlach, Nico Piatkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08815 (`arXiv:2203.08815v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical constructions, derivations, and results of Christian Bauckhage, Thore Gerlach, and Nico Piatkowski, *"QUBOs for Sorting Lists and Building Trees"* (`arXiv:2203.08815`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes the complete chain from permutation-matrix sorting via the Hardy–Littlewood–Pólya rearrangement inequality to binary linear programs, exact penalized QUBOs, bipolar Ising formulations, Hopfield network energy minimization, binary search tree (BST) and $b$-ary maximum heap construction, and the paper's $n = 7$ numerical examples. Upstream canonical carriers are reused directly:

- `Mathlib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kronecker`, `⊗ₖ`), `Mathlib.LinearAlgebra.Matrix.Permutation` (`Equiv.Perm.permMatrix`), `Mathlib.Algebra.Order.Rearrangement` (`Monovary`), `Mathlib.Analysis.Convex.DoublyStochasticMatrix` (`doublyStochastic`), `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace`), and `Mathlib.Data.Tree.Basic` (`BinaryTree`).
- `PaperLib.LinearAlgebra.Matrix.NonnegCyclic` (`Matrix.IsPermutationMatrix`).
- `CslibFrontier.DataStructure.SearchTree.Basic` (`Cslib.DataStructure.SearchTree.Ordered`, `elements`, `contains`, `contains_eq_true`, `card_elements`).

## Module Structure

- `Papers/arxiv_2203_08815.lean` — Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2203_08815`.
- `Papers/arxiv_2203_08815/Defs.lean` — Core definitions: binary/bipolar predicates, affine bijection `binaryToBipolar`/`bipolarToBinary`, QUBO/Ising/Hopfield objectives and minimizers, column-major `vecMat`/`matVec`, Kronecker matrices `matN`/`matCr`/`matCc`, QUBO parameters `quboMatR`/`quboVecR`, `L¹`-normalization `l1Normalize`, BFS tree reconstruction `bfsToTree`, general BST program `bstProgram`, `b`-ary max-heap predicate `IsMaxHeap`, and the paper's $n = 7$ vectors.
- `Papers/arxiv_2203_08815/Vectorization.lean` — Appendix Lemma 1 (`lem:1`), Section 1.1 permutation-matrix characterization, Section 2 Kronecker vectorization identities (`eq:qubo-step2`, `eq:matCr`, `eq:matCc`), squared Euclidean norm expansions, and the Lagrangian-to-QUBO algebraic identity (`eq:matR`, `eq:vecR`).
- `Papers/arxiv_2203_08815/SortingQubo.lean` — Rearrangement-inequality characterization of the matrix LP (`eq:qubo-step1`) and vector LP (`eq:qubo-step3`), exact penalty theorem proving equivalence with the unconstrained QUBO (`eq:qubo-step4`), rigorous verification of the `L¹`-normalized $\lambda_r = \lambda_c = n$ parameterization (`eq:normalization`, `eq:parameters`), and counterexample for transposed matricization (`main.tex:210, 245, 431`).
- `Papers/arxiv_2203_08815/TreesAndHeaps.lean` — Structure-preserving breadth-first serialization (`main.tex:265`), BST QUBO correctness targeting `Cslib.DataStructure.SearchTree.Ordered` (for arbitrary $n$ via `bstProgram n` and for $n = 7$, Eq. 20), and $b$-ary max-heap QUBO correctness (for arbitrary $n, b$ and for $n = 7$, Eq. 21).
- `Papers/arxiv_2203_08815/IsingHopfield.lean` — Binary-to-bipolar Ising equivalence (`eq:Ising`), Hopfield energy equivalence (`eq:Hopfield`), zero-diagonal Hopfield weight shift (matching Figure 3), end-to-end Ising/Hopfield sorting/tree/heap theorems, single-spin-flip local-minimum landscape analysis (`main.tex:399`), and full verification of Section 4.5's $n = 7$ examples (Eqs. 26–32).

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2203_08815.*`) |
| :--- | :--- |
| §1.1, Eqs. (2)–(4) (`main.tex:131–135`) | `isPermutationMatrix_iff_binary_row_col_sum`, `isPermutationMatrix_iff_binary_doublyStochastic` |
| Appendix Lemma 1 (`lem:1`, `main.tex:462–498`) | `lemma1_vectorization_explicit`, `lemma1_vectorization`, `blockRowVec_dotProduct_vecMat` |
| §2, Eq. (7) (`eq:qubo-step1`, `main.tex:166–175`) | `isMatrixLPMinimizer_iff_monovary`, `sorting_matrix_lp_iff_monotone` |
| §2, Eqs. (8)–(12) (`eq:matN`–`eq:matCc`, `main.tex:181–195`) | `matN_mulVec_vecMat`, `matCr_mulVec_vecMat`, `matCc_mulVec_vecMat` |
| §2, Eq. (13) (`eq:qubo-step3`, `main.tex:199–208`) | `isVectorLPMinimizer_iff_isMatrixLPMinimizer`, `isVectorLPMinimizer_iff_monovary` |
| §2, Eqs. (14)–(18) (`eq:matR`, `eq:vecR`, `main.tex:213–238`) | `eq_one_iff_sqNorm_sub_one_eq_zero`, `sqNorm_matCr_sub_one_expand`, `sqNorm_matCc_sub_one_expand`, `quboLagrangian_eq_quboObj`, `quboMatR_isSymm` |
| §2, Eq. (19) (`eq:qubo-step4`, `main.tex:239–245`) | `qubo_minimizer_isPermutationMatrix`, `qubo_minimizer_iff_monovary`, `sorting_qubo_minimizer_iff_monotone`, `exists_qubo_minimizer` |
| §3, BFS serialization (`main.tex:265`) | `subtreeAt_bfsToTree`, `elements_bfsToTree` |
| §3, BST QUBOs & Eq. (20) (`main.tex:267–273`) | `ordered_bfsToTree_bstProgram`, `bstProgram_seven_eq_treeProgram7`, `bst_qubo_minimizer_ordered`, `bst_qubo_minimizer_weakBST`, `bst_qubo_seven_ordered` |
| §3, Max-heap QUBOs & Eq. (21) (`main.tex:273–291`) | `isMaxHeap_of_monovary`, `isStrictMaxHeap_reverseWeights`, `isStrictMaxHeap_heapProgram7`, `maxHeap_qubo_minimizer_of_program`, `maxHeap_qubo_minimizer_reverseWeights`, `maxHeap_qubo_seven` |
| §4.1–4.2, Eqs. (22)–(23) (`eq:normalization`, `eq:parameters`, `main.tex:362–378`) | `l1Norm_l1Normalize`, `monovary_l1Normalize_iff`, `normalized_qubo_exact`, `normalized_sorting_qubo_exact` |
| §4.3, Eq. (24) (`eq:Ising`, `main.tex:380–388`) | `quboObj_bipolarToBinary_eq`, `isQuboMinimizer_iff_isIsingMinimizer`, `isIsingMinimizer_iff_isQuboMinimizer` |
| §4.4, Eq. (25) (`eq:Hopfield`, `main.tex:390–398`) | `hopfieldEnergy_eq_isingObj`, `isHopfieldMinimizer_iff_isQuboMinimizer`, `hopfieldEnergy_zeroDiag_eq`, `isHopfieldMinimizer_zeroDiag_iff`, `hopfield_sorting_minimizer_iff_monotone`, `hopfield_bst_minimizer_ordered`, `hopfield_maxHeap_minimizer` |
| §4.5, Eqs. (26)–(32) & Fig. 3 (`main.tex:414–439`) | `paperPermS_mulVec_paperX7`, `paperPermT_mulVec_paperX7`, `paperPermH_mulVec_paperX7`, `section4_5_seven_element_examples_verified` |

## Formalization Notes

1. **Un-transposed matricization `P = mat(z_*)` (`main.tex:179, 210, 245, 431`, `arXiv:2203.08815`)**:
   In Section 1.1 (`main.tex:138`) and Appendix Lemma 1 (`main.tex:472–475`), $\operatorname{vec}(\mathbf{M})$ stacks the columns of $\mathbf{M}$ and $\operatorname{mat}(\mathbf{v})$ reverses $\operatorname{vec}$ ($\operatorname{mat}(\operatorname{vec}(\mathbf{M})) = \mathbf{M}$). Under Eq. (8a) ($\mathbf{z} = \operatorname{vec}(\mathbf{Z})$, `main.tex:181`) and Eq. (9) ($\mathbf{Z}^\intercal \mathbf{n} = \mathbf{N}\mathbf{z}$, `main.tex:184`), the vector LP (`eq:qubo-step3`) and QUBO (`eq:qubo-step4`) directly minimize $-(\mathbf{Z}\mathbf{x})^\intercal \mathbf{n}$, so the sorting permutation matrix is $\mathbf{P} = \operatorname{mat}(\mathbf{z}_*)$ rather than $\operatorname{mat}(\mathbf{z}_*)^\intercal$ (the prose at `main.tex:179` briefly says "vectorizing $\mathbf{Z}^\intercal$" before writing $\mathbf{z} = \operatorname{vec}(\mathbf{Z})$ in Eq. (8a), and `main.tex:210, 245, 431` write $\mathbf{P} = \operatorname{mat}(\mathbf{z}_*)^\intercal$, which would only match row-major reshaping). In `Papers.arxiv_2203_08815.transpose_matricization_not_monotone_counterexample`, we exhibit a concrete counterexample (`n = 3`, $\mathbf{x} = [2, 3, 1]^\intercal$) where $\mathbf{z}_*$ minimizes both `eq:qubo-step3` and `eq:qubo-step4` (with `L¹`-normalization and $\lambda_r = \lambda_c = 3$), $\operatorname{mat}(\mathbf{z}_*)\mathbf{x} = [1, 2, 3]^\intercal$ is sorted, while $\operatorname{mat}(\mathbf{z}_*)^\intercal \mathbf{x} = [3, 1, 2]^\intercal$ is not monotone. All downstream sorting, BST, max-heap, Ising, Hopfield, and $n = 7$ theorems are proved with the corrected recovery $\mathbf{P} = \operatorname{mat}(\mathbf{z}_*)$, which also reproduces the exact terminal states and outputs $\mathbf{y}_S, \mathbf{y}_T, \mathbf{y}_H$ of Figure 3 and Eqs. (30)–(32).

2. **Single-spin-flip local minima of the Hopfield energy (`main.tex:399`, `arXiv:2203.08815`)**:
   Section 4.4 (`main.tex:399`) remarks informally that the Hopfield energy landscape for sorting or reordering does not suffer from spurious local minima. With the paper's `L¹`-normalized parameterization $\lambda_r = \lambda_c = n$ (and more generally whenever $0 \le n_i \le M$ and $M \|\mathbf{x}\|_1 < \lambda_r + \lambda_c$), flipping any single spin from any permutation-matrix state incurs a penalty increase of $\lambda_r + \lambda_c$ that strictly exceeds the maximum possible objective change $|n_i x_j| \le M \|\mathbf{x}\|_1$. Accordingly, `Papers.arxiv_2203_08815.permMatrix_strict_singleFlip_localMin` proves that every permutation-matrix state is a strict Hamming-1 local minimum of both the unmodified and zero-diagonal Hopfield energies, and `Papers.arxiv_2203_08815.hopfield_spurious_local_min_counterexample` constructs an explicit suboptimal strict local minimum for $n = 2$, $\mathbf{x} = [2, 1]^\intercal$, $\mathbf{n} = [1, 2]^\intercal$, $\lambda_r = \lambda_c = 2$. Global optimality of the Hopfield/Ising formulation itself (`eq:Ising`, `eq:Hopfield`) is unaffected and is proved in full.

3. **Zero-diagonal Hopfield energy convention in Figure 3 (`main.tex:304–356`, `main.tex:392–397`)**:
   Substituting $\mathbf{W} = -2\mathbf{Q}$ directly into `eq:Hopfield` leaves nonzero diagonal entries on $\mathbf{W}$, whereas standard Hopfield networks (and the numerical energy values in Figure 3, e.g., $E(\mathbf{s}_0) \approx -673.5$ and $E(\mathbf{s}_7) \approx -776.4$) set $\operatorname{diag}(\mathbf{W}) = \mathbf{0}$. Because $s_i^2 = 1$ for every bipolar state $\mathbf{s} \in \{-1, +1\}^N$, `Papers.arxiv_2203_08815.hopfieldEnergy_zeroDiag_eq` and `Papers.arxiv_2203_08815.isHopfieldMinimizer_zeroDiag_iff` verify that zeroing the diagonal shifts the energy by the state-independent constant $\frac{1}{2}\operatorname{tr}(\mathbf{W})$ and preserves all global minimizers and single-flip energy differences.

4. **Strict vs. weak ordering for binary search trees (`main.tex:263–271`)**:
   Strict binary search tree ordering (`Cslib.DataStructure.SearchTree.Ordered`, requiring $x < a$ in the left subtree and $a < x$ in the right subtree) requires distinct input entries (`Function.Injective x`). We prove strict BST correctness (`bst_qubo_minimizer_ordered`, `bst_qubo_seven_ordered`) under `Function.Injective x`, and additionally prove weak BST correctness (`bst_qubo_minimizer_weakBST`) for arbitrary (possibly repeated) real inputs. For $L^1$-normalization (`eq:normalization`), the denominator $\sum_j |x_j|$ is nonzero precisely when $\mathbf{x} \neq \mathbf{0}$, which is stated explicitly as a hypothesis in the normalized QUBO theorems.
