# Physical Zero-Knowledge Proofs for Flow Free, Hamiltonian Cycles, and Many-to-Many $k$-Disjoint Covering Paths (`arXiv:2202.04113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eammon Hart and Joshua A. McGinnis, *"Physical Zero-knowledge Proofs for Flow Free, Hamiltonian Cycles, and Many-to-many k-disjoint Covering Paths"* (`arXiv:2202.04113`), establishing perfect completeness, perfect soundness, exact perfect zero-knowledge (with witness indistinguishability and Bayesian posterior invariance), and card-complexity bounds for all three card-based protocols.

## Source & Attribution

- **Title**: *Physical Zero-knowledge Proofs for Flow Free, Hamiltonian Cycles, and Many-to-many k-disjoint Covering Paths*
- **Author(s)**: Eammon Hart, Joshua A. McGinnis
- **Copyright**: Copyright © 2022 Eammon Hart, Joshua A. McGinnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04113 (`arXiv:2202.04113v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live in `namespace Papers.arxiv_2202_04113` and are exported via `Papers/arxiv_2202_04113.lean`. The formalization builds directly on Mathlib's `SimpleGraph`, `SimpleGraph.Walk.IsHamiltonianCycle`, `SimpleGraph.Walk.IsHamiltonian`, `SimpleGraph.pathGraph`, and `SimpleGraph.boxProd`, together with `Cslib.Probability.PMF` (`uniformOfFintype`, `posteriorDist`, `posteriorDist_eq_prior_of_outputIndist`) and `CslibFrontier.Probability.PMF.Uniform`.

Zero-knowledge is formalized by modeling the full joint probability mass function (`PMF`) of every face-up card and revealed indexing permutation across all protocol phases, and proving exact distributional equality against a solution-independent simulator for every honest witness and every public edge/wall layout.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2202_04113.Cards` | Two-suit card stacks `CardStack k`, encodings `encodeCard` / `encodeFin`, cyclic shifts, Steps 5–8 adjacent-number subprotocol (`adjacentCheckPasses`, `adjacentCheckView`), global stack check (`globalStackAccepts`, `globalStackView`), `PMF` invariance helpers, and `cyclicLabeling_walk_spec`. |
| `Papers.arxiv_2202_04113.HamiltonianCycle` | Section 2 Hamiltonian cycle protocol (Lemmas 2.1–2.3), Section 4 $\Theta(\|E\|\|V\|)$ card complexity, `2 × 3` grid witness, and the Step 11 literal-wording counterexample. |
| `Papers.arxiv_2202_04113.DisjointPathCover` | Section 4 paired and unpaired many-to-many $k$-disjoint covering paths, $k = 1$ equivalence with Hamiltonian paths, honest deployments, perfect completeness, and $\Theta(\|E\|\|V\|)$ card complexity with $k$-cancellation. |
| `Papers.arxiv_2202_04113.DisjointPathCoverSoundness` | Section 4 perfect soundness for both unpaired and paired many-to-many $k$-disjoint covering path protocols. |
| `Papers.arxiv_2202_04113.DisjointPathCoverZK` | Section 4 probabilistic transcripts, simulators, transcript-level completeness, exact zero-knowledge, witness indistinguishability, Bayesian posterior invariance, and non-degenerate $K_6$ ($k = 2$) witness. |
| `Papers.arxiv_2202_04113.FlowFree` | Section 3 Flow Free protocol on `gridGraph m n = pathGraph m □ pathGraph n` (Lemmas 3.1–3.3), Section 4 $\Theta((mn)^2)$ card complexity, `3 × 3` non-simple path witness, and the `2 × 4` literal global-check counterexample. |
| `Papers.arxiv_2202_04113` | Root export module importing all six submodules. |

## Main Results

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2202_04113.*`) | Scope |
| --- | --- | --- |
| Section 2, Lemma 2.1 (Perfect Completeness, `main.tex:195`) | `ham_perfect_completeness`, `ham_perfect_completeness_transcript` | Exact & transcript-level |
| Section 2, Lemma 2.2 (Perfect Soundness, `main.tex:207`) | `ham_perfect_soundness`, `ham_perfect_soundness_reject` | Any nonempty finite `SimpleGraph V` |
| Section 2, Lemma 2.3 (Zero-Knowledge, `main.tex:222`) | `ham_zero_knowledge`, `ham_witness_indistinguishable`, `ham_posterior_eq_prior` | Exact `PMF` equality & Bayesian |
| Section 3, Lemma 3.1 (Perfect Completeness, `main.tex:307`) | `flowFree_perfect_completeness`, `flowFree_perfect_completeness_transcript` | Exact & transcript-level |
| Section 3, Lemma 3.2 (Perfect Soundness, `main.tex:320`) | `flowFree_perfect_soundness`, `flowFree_perfect_soundness_reject` | Any $m \times n$ grid & $k \ge 1$ |
| Section 3, Lemma 3.3 (Zero-Knowledge, `main.tex:335`) | `flowFree_zero_knowledge`, `flowFree_witness_indistinguishable`, `flowFree_posterior_eq_prior` | Exact `PMF` equality & Bayesian |
| Section 4, $k = 1$ Hamiltonian Path Special Case (`main.tex:354`) | `pairedDPC_one_iff_isHamiltonian`, `unpairedDPC_one_iff_isHamiltonian` | Exact iff with `Walk.IsHamiltonian` |
| Section 4, Paired Many-to-Many $k$-DPC (`main.tex:354`) | `pairedDPC_perfect_completeness`, `pairedDPC_perfect_completeness_transcript`, `pairedDPC_perfect_soundness`, `pairedDPC_zero_knowledge`, `pairedDPC_witness_indistinguishable`, `pairedDPC_posterior_eq_prior` | Arbitrary finite `SimpleGraph V` |
| Section 4, Unpaired Many-to-Many $k$-DPC (`main.tex:354`) | `unpairedDPC_perfect_completeness`, `unpairedDPC_perfect_completeness_transcript`, `unpairedDPC_perfect_soundness`, `unpairedDPC_zero_knowledge`, `unpairedDPC_witness_indistinguishable`, `unpairedDPC_posterior_eq_prior` | Arbitrary finite `SimpleGraph V` with sink column scramble |
| Section 4, Card Complexity (`main.tex:356`) | `hamTotalCards_theta_bounds`, `dpcEncodingCards_eq`, `dpcTotalCards_theta_bounds`, `flowFreeEncodingCards_eq`, `flowFreeTotalCards_theta_bounds` | $\Theta(\|E\|\|V\|)$ on general graphs; $\Theta((mn)^2)$ on grids with $k$-cancellation |
| Non-degenerate Witnesses | `ham_protocol_nonvacuous`, `dpc_protocol_nonvacuous`, `flowFree_nonSimple_witness` | `2 × 3` grid, $K_6$ ($k=2$, paired & swapped unpaired), and `3 × 3` non-simple Flow Free |

## Formalization Notes

Two minor literal-wording omissions in the global-check steps of `arXiv:2202.04113` were identified and formally verified during formalization. In both cases, the authors' own completeness and soundness proofs implicitly assume that every revealed stack in the global check is a well-formed encoding (containing at most one $\heartsuit$), and adding this single-heart-per-stack check yields the full unconditional soundness theorems proved above.

1. **Section 2, Step 11 (`main.tex:131`, `arXiv:2202.04113`)**: The literal wording of Step 11 checks only that each encoding $E_n(i)$ for $i \in \{1, \dots, n\}$ appears once among the shuffled stacks, without explicitly verifying that the remaining $|E| - n$ stacks are valid encodings $E_n(0)$ (all spades). The soundness proof (`main.tex:217`) assumes every edge stack encodes a value in $\{0, \dots, n\}$. If non-cycle edges are allowed to carry multi-heart stacks, a cheating prover can fool a literal Step 11 verifier on a non-Hamiltonian graph. We prove this formally in `Papers.arxiv_2202_04113.ham_literal_step11_counterexample` on a connected 8-vertex graph (two disjoint $K_4$ cliques joined by a single bridge, which has no Hamiltonian cycle): placing two disjoint 4-cycles with a multi-heart stack $\{4, 8\}$ on the two closing edges and $E_8(4), E_8(8)$ on two unused diagonals passes Steps 4–8 and the literal Step 11 check (`hamLiteralStep11Accepts`), while failing the well-formed global check (`hamGlobalAccepts` / `hamAccepts`).

2. **Section 3, Global Check Step 2 (`main.tex:303`, `arXiv:2202.04113`)**: The literal wording of Step 2 of Checking Global Properties checks only that each row of the shuffled Type II stacks contains exactly one $\heartsuit$, without explicitly verifying that each column (Type II stack) is a valid encoding $E_{mn-k}(j)$ (at most one $\heartsuit$ per stack), whereas the completeness and soundness proofs (`main.tex:316`, `main.tex:330`) rely on each stack being a valid encoding. We prove in `Papers.arxiv_2202_04113.flowFree_literal_globalCheck_counterexample` on an unsolvable $2 \times 4$ board with $k = 2$ terminal pairs ($(0,0)\text{–}(0,1)$ and $(1,0)\text{–}(1,1)$) that a cheating prover can mark the two terminal-to-terminal edges (whose Type II stacks are never inspected by any non-terminal cell) and a disjoint 4-cycle in columns 2–3 carrying Type II stacks $E_6(1), E_6(2), E_6(3)$ and the multi-heart stack $\{4, 5, 6\}$. This deployment passes every terminal check, every non-terminal Type I and Type II check, and the literal row-only global check (`dpcLiteralRowGlobalAccepts`), while failing the well-formed global check (`dpcGlobalAccepts` / `flowFreeAccepts`).
