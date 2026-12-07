# Determinants from Homomorphisms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Radu Curticapean**, *Determinants from homomorphisms* (`arXiv:2204.10718v1`).

## Source & Attribution

- **Title**: *Determinants from homomorphisms*
- **Author(s)**: Radu Curticapean (IT University of Copenhagen, BARC Copenhagen)
- **Copyright**: Copyright © 2022 Radu Curticapean (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2204.10718](https://arxiv.org/abs/2204.10718) (`arXiv:2204.10718v1`, posted 2022-04-22; arXiv `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2204_10718.lean` and `Papers/arxiv_2204_10718/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2204.10718v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by or affiliation with the original author or copyright holder.

## Mathematical Scope

Every definition, lemma, corollary, claim, and theorem in `arXiv:2204.10718v1` is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions:

- **Combinatorial cycle-cover expansion (Sections 1 & 2.1)**:
  The Leibniz determinant formula, the cycle-count permutation sign formula $\mathrm{sgn}(\pi) = (-1)^{n + \sigma(\pi)}$, the Girard–Newton recurrence, $k$-partial cycle covers $\mathcal{C}(n, k)$, partition formats $\lambda \vdash k$, $k$-partial determinants $\det_k(A)$, canonical directed cycles $C_\ell$ and cycle-cover digraphs $C_\lambda$, format-grouped subgraph counts $\mathrm{sub}(C_\lambda \to A)$, and the automorphism formula $\mathrm{aut}(C_\lambda) = \prod_{\ell=1}^n s_\ell(\lambda)! \cdot \ell^{s_\ell(\lambda)}$.
- **Subgraphs, embeddings, quotient multigraphs, and Kronecker blow-ups (Sections 2.2 & 2.3)**:
  Weighted homomorphism and embedding counts from finite directed multigraphs (permitting self-loops and parallel edges) into matrices, $\hom(C_\ell \to A) = \mathrm{tr}(A^\ell)$, component multiplicativity $\hom(C_\lambda \to A) = \prod_{\ell=1}^n \mathrm{tr}(A^\ell)^{s_\ell(\lambda)}$, quotient multigraphs $H/\rho$, recursive homomorphism-basis inversion expressing $\mathrm{emb}(H \to A)$ as $\hom(H \to A)$ plus lower-order homomorphism counts (Lemma 1) and the partial-determinant expansion (Corollary 2), Kronecker blow-up identities $\hom(F \to A \otimes J_t) = t^{|V(F)|} \hom(F \to A)$ (Claim 3) and $\det_n(A \otimes J_t) = t^n \det_n(A)$ (Claim 4), polynomial coefficient comparison eliminating all lower-order terms, the partition-trace determinant formula
  $$\det(A) = (-1)^n \sum_{\lambda \vdash n} (-1)^{|\lambda|} \prod_{\ell=1}^n \frac{\mathrm{tr}(A^\ell)^{s_\ell(\lambda)}}{s_\ell(\lambda)! \cdot \ell^{s_\ell(\lambda)}}$$
  over characteristic-zero fields and commutative $\mathbb{Q}$-algebras, and the general matrix-functional homomorphism theorem paired with a $2 \times 2$ permanent sharpness witness.
- **Arithmetic circuit complexity and parallel determinant algorithms (Section 3)**:
  Division-free bounded fan-in ($\le 2$) straight-line arithmetic circuits with sequential and parallel combinators, balanced binary summation trees, naive $O(\log n)$-depth / $O(n^3)$-size and Strassen $O(n^{\log_2 7})$ matrix multiplication circuits, the unconditional $n^2$ gate lower bound and matrix multiplication exponent $\omega(R) \in [2, \log_2 7] \subset [2, 3)$, the generating-polynomial factorization $\det(A) = (-1)^n [X^n] \prod_{\ell=1}^n p_\ell(X)$, $O(n^3)$-operation trace-to-determinant circuits (Lemma 5), $O(n^{\omega + 1})$-operation sequential determinant circuits (Theorem 6, proved both for any achievable matrix-multiplication exponent and at the infimum $\omega(K)$), $O(\log^2 n)$-depth and $O(n^4 \log n) = \tilde{O}(n^4)$-size bounded fan-in parallel determinant circuits (Theorem 7), and a joint $3 \times 3$ non-degenerate benchmark over $\mathbb{Q}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2204.10718v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2204_10718.lean` | Re-exports all seven modules below |
| §1 Introduction (`eq: leibniz`, Girard–Newton) & §2.1–2.2 Cycle covers & automorphisms (`eq: def-partial-sign`, `eq: det-cc`, `eq: cycles-by-format`, `eq: aut-cc`) | `Papers/arxiv_2204_10718/CycleCovers.lean` | `det_eq_sum_perm_sign_prod`, `perm_sign_eq_neg_one_pow_add_orbitCount`, `girard_newton_esymm`, `PartialCycleCover`, `partialDet`, `partialDet_eq_sum_partialCycleCover`, `partialDet_eq_sum_partition_subCount`, `cycleDigraph`, `cycleCoverDigraph`, `autCount`, `autCount_cycleCoverDigraph`, `card_fiber_inducedCycleCover` |
| §2.2–2.3 Directed multigraph homomorphisms, quotients & Kronecker blow-ups (`eq: hom-def`, `eq: hom-emb-1`, `eq: emb-hom-1`, `lem: emb-hom`, `claim: hom-blowup`) | `Papers/arxiv_2204_10718/QuiverHom.lean` | `quiverHomCount`, `quiverEmbCount`, `digraphHomCount`, `DiMultigraph`, `QuotientQuiver`, `quiverHomCount_eq_sum_setoid_embCount`, `exists_embCount_eq_homCount_add_lowerOrder`, `kroneckerBlowup`, `DiMultigraph.homCount_kroneckerBlowup` |
| §1 & §2.2–2.3 Partition-trace determinant formula (`eq: hom-cc`, `eq: sub-emb-aut`, `cor: det-hom`, `eq: lifted-det-hom`, `claim: det-blowup`, `eq: det-to-hom`, `eq: det-partsum`) | `Papers/arxiv_2204_10718/DeterminantFormula.lean` | `digraphHomCount_cycleDigraph`, `digraphHomCount_cycleCoverDigraph_of_le`, `subCount_eq_embCount_div_autCount`, `exists_partialDet_eq_homCount_add_lowerOrder`, `principalMinorSum_kroneckerBlowup`, `det_eq_sum_partition_homCount`, `det_eq_sum_partition_trace_pow`, `matrixFunctional_eq_sum_homCount`, `permanent_sharpness_witness` |
| §3 Bounded fan-in straight-line arithmetic circuits & combinators | `Papers/arxiv_2204_10718/ArithmeticCircuit.lean` | `ArithWire`, `ArithGate`, `ArithGate.fanIn_le_two`, `ArithCircuit`, `ArithCircuit.eval`, `ArithCircuit.depth`, `ArithCircuit.comp`, `ArithCircuit.prod`, `ArithCircuit.pi`, `balancedSumCircuit` |
| §1 & §3 Matrix multiplication circuits, $n^2$ gate lower bound, Strassen & $\omega(R) < 3$ | `Papers/arxiv_2204_10718/MatrixMulCircuit.lean` | `ComputesMatMul`, `naiveMatMulCircuit`, `card_sq_le_size_of_computesMatMul`, `strassenMatMulCircuit`, `IsMatMulExponent`, `matrixMulExp`, `two_le_matrixMulExp`, `matrixMulExp_lt_three` |
| §3 Generating polynomials, truncated convolution & repeated-squaring power circuits | `Papers/arxiv_2204_10718/TracePolyCircuit.lean` | `tracePartitionSum`, `traceFactorPoly`, `tracePartitionSum_eq_sign_mul_coeff_prod`, `truncPolyMulCircuit`, `detFromTracesCircuit`, `detFromMatMulCircuit`, `matPowCircuit`, `parallelDetCircuit` |
| §3 Algorithmic determinant theorems (`lem: dp`, sequential $O(n^{\omega+1})$, parallel $O(\log^2 n)$ depth / $\tilde{O}(n^4)$ size) & joint benchmark | `Papers/arxiv_2204_10718/Algorithms.lean` | `det_eq_sign_mul_coeff_prod_traceFactorPoly`, `eval_detFromTracesCircuit_eq_det`, `exists_circuit_det_from_traces_cubic`, `isDetExponent_add_one_of_isMatMulExponent`, `isDetExponent_matrixMulExp_add_one_add`, `sInf_isDetExponent_le_matrixMulExp_add_one`, `exists_parallel_boundedFanIn_det_circuit`, `benchmarkMatrix3_joint_verification` |
