# Communication Complexity of Collision (`arXiv:2208.00029`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mika Göös and Siddhartha Jain, *Communication Complexity of Collision* (`arXiv:2208.00029`, `collision.tex`).

Every compiled definition, upper bound, lemma, claim, and main theorem in `collision.tex`—including the cited Aaronson–Shi–Kutin approximate degree lower bound and Sherstov's randomized and entanglement-assisted quantum `Ver`-lifting theorems—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Communication Complexity of Collision*
- **Author(s)**: Mika Göös, Siddhartha Jain
- **Copyright**: Mika Göös, Siddhartha Jain
- **Source**: https://arxiv.org/abs/2208.00029 (`arXiv:2208.00029v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2208_00029` and are re-exported by `Papers/arxiv_2208_00029.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `IsOneToOne`, `IsTwoToOne`, `colFn`, `biColFn`, `biColRel`, `phpRel`, `biPHPRel`, `RectangularReduces`, `IsRegular`, `ver`, `verBits`, `colCompose`, `colBoolFn`, `partialCompose`, `IsPartialApprox`, `partialApproxDegree`, `QuantumProtocol`, rectangular reduction monotonicity |
| `UpperBounds.lean` | Deterministic $O(\sqrt{N}\log N)$ and public-coin randomized $O(N^{1/4}\log N)$ protocols for $\mathrm{BiCol}_N$ |
| `Regular.lean` | Lemma 6 (`ver_isRegular`, `verBits_isRegular`), `xor_isRegular`, random self-reducibility of regular functions, and witness `literal_def_reg_unsatisfiable` for `collision.tex:218` |
| `Unfolding.lean` | Theorem 8 (`col_compose_rectangularReduces_biCol`: $\mathrm{Col}_N \circ g \le \mathrm{BiCol}_{N^{2k}}$) and Claim 9 properties (i)–(iv) |
| `CoppersmithRivlin.lean` | Self-contained proof of the Coppersmith–Rivlin polynomial extrapolation bound (`coppersmithRivlin_extrapolation`) |
| `CollisionDegree.lean` | Self-contained proof of the Aaronson–Shi–Kutin collision approximate degree lower bound (`col_approxDegree_lower_bound`) |
| `QuantumOps.lean` | Born-rule probability invariants and zero-qubit entanglement-assisted mixtures (`QuantumProtocol.comapMixMap`) |
| `QuantumRepeat.lean` | Independent repetition (`QuantumProtocol.repeatRun`), majority amplification (`ecomplexity_one_sixth_le_one_third`), and exponential-moment Bernoulli tail bounds |
| `QuantumVerify.lean` | Self-contained Naimark dilation (`exists_naimark_unitary`) and post-measurement factored-predicate verification (`QuantumProtocol.verifyPred`) |
| `SherstovDual.lean` | LP duality for `partialApproxDegree`, spectral norm bound `verDualMatrix_l2_opNorm_sq_le`, and randomized `Ver`-lifting (`sherstov_ver_randomized_lifting`) |
| `SherstovLifting.lean` | Kremer–Yao quantum protocol decomposition, Schmidt–Frobenius correlation bound, and entanglement-assisted quantum `Ver`-lifting (`sherstov_ver_quantum_lifting`) |
| `SearchReduction.lean` | Theorem 10 (`biCol_rand_le_biPHP`, `biCol_quantum_le_biPHP_one_fifth`, unconditional $\varepsilon = 1/3$ `biCol_quantum_le_biPHP_one_third`) and 0-qubit impossibility (`one_le_biPHP_quantum_ecomplexity`) |
| `Main.lean` | Lemma 7, 4×-duplication `biCol_le_biCol_succ`, Theorem 1 (`biCol_randomized_lower_bound`, `biCol_quantum_lower_bound`), Theorem 2 (`biPHP_randomized_lower_bound`, `biPHP_quantum_lower_bound`), and concrete non-vacuity witnesses |

## Result Coverage

| Source item (`collision.tex`) | Lean declaration (`Papers.arxiv_2208_00029.*`) | Notes |
| :--- | :--- | :--- |
| §1 (`collision.tex:149-161`) $\mathrm{Col}_N$, $\mathrm{BiCol}_N$ | `colFn`, `biColFn`, `biColRel` | $N = 2^{2m}$ ($n = 2m$ even) |
| §1 (`collision.tex:163-167`) Upper bounds | `biCol_det_upper_bound`, `biCol_rand_upper_bound` | $O(\sqrt{N}\log N)$ deterministic; $O(N^{1/4}\log N)$ randomized |
| Theorem 1 (`thm:main`, `collision.tex:170-172`) | `biCol_randomized_lower_bound`, `biCol_quantum_lower_bound` | $R_{1/3}(\mathrm{BiCol}_N) = \Omega(N^{1/12})$ and $Q^*_{1/3}(\mathrm{BiCol}_N) = \Omega(N^{1/12})$ for all $m \ge 1$ |
| §1 (`collision.tex:178-183`) $\mathrm{PHP}^M_N$, $\mathrm{BiPHP}^M_N$ | `phpRel`, `biPHPRel`, `biPHPRel_total` | Total for all $M > N = 2^{2m}$ |
| Theorem 2 (`thm:search`, `collision.tex:187-189`) | `biPHP_randomized_lower_bound`, `biPHP_quantum_lower_bound`, `biPHP_quantum_lower_bound_one_fifth` | $R_{1/3}(\mathrm{BiPHP}^{2N}_N) = \Omega(N^{1/12})$ and $Q^*_{1/3}(\mathrm{BiPHP}^{2N}_N) = \Omega(N^{1/12})$ for all $m \ge 1$ |
| Definition 3 (Rectangular reduction, `collision.tex:209-211`) | `RectangularReduces`, `protocol_ecomplexity_le_of_rectangularReduces`, `publicCoin_ecomplexity_le_of_rectangularReduces`, `QuantumProtocol.ecomplexity_le_of_rectangularReduces` | Monotonicity for deterministic, public-coin, and quantum models |
| Definition 4 (`def:reg`, `collision.tex:217-219`) | `IsRegular`, `xor_isRegular`, `regular_randomSelfReducible` | Uses intended regular-action equation; see Formalization Notes |
| Definition 5 (`Ver`, `collision.tex:222-224`) | `ver`, `verBits` | Versatile gadget $\mathrm{Ver}\colon \mathbb{Z}_4 \times \mathbb{Z}_4 \to \{0, 1\}$ and 2-bit-string counterpart |
| Lemma 6 (`collision.tex:226-241`) | `ver_isRegular`, `verBits_isRegular` | Explicit 8-element dihedral symmetry group `verSymGroup` |
| Lemma 7 (`lem:lift`, `collision.tex:265-270`) | `col_ver_randomized_lower_bound`, `col_ver_quantum_lower_bound` | Proved unconditionally via `col_approxDegree_lower_bound`, `sherstov_ver_randomized_lifting`, `sherstov_ver_quantum_lifting` |
| Theorem 8 & Claim 9 (`thm:reduction2dec`, `collision.tex:273-333`) | `col_compose_rectangularReduces_biCol` | General regular gadget unfolding $\mathrm{Col}_N \circ g \le \mathrm{BiCol}_{N^{2k}}$ |
| Theorem 10 (`thm:reduction2search`, `collision.tex:341-359`) | `biCol_rand_le_biPHP`, `biCol_quantum_le_biPHP_one_fifth`, `biCol_quantum_le_biPHP_one_third` | Planted-shuffle symmetry plus classical and quantum verification |

## Formalization Notes

- **Regular-action equation in Definition 4 (`def:reg`, `collision.tex:218`, `arXiv:2208.00029`)**: The source prints the condition for the subgroup $S \le S_X \times S_Y$ acting on each fiber $f^{-1}(b)$ as "there is a unique $s \in S$ with $s(x, y) = s(x', y')$". Because every $s \in S$ acts bijectively on $X \times Y$, the literally printed equation $s(x, y) = s(x', y')$ has no solution whenever $(x, y) \neq (x', y')$ (verified formally by `Papers.arxiv_2208_00029.literal_def_reg_unsatisfiable`). As confirmed by the rest of Section 2 (random self-reducibility, the `XOR` example, and the proof of Lemma 6), the intended equation is the standard simply transitive (regular) action condition $s(x, y) = (x', y')$, which is what `Papers.arxiv_2208_00029.IsRegular` formalizes and uses throughout.
- **Unconditional $\varepsilon = 1/3$ quantum search reduction (`collision.tex:187-189, 341-359`)**: The paper's classical search-to-decision reduction checks candidate collisions using 2 bits of communication to avoid false positives, giving $R_{1/3}(\mathrm{BiCol}_N) \le 5 R_{1/3}(\mathrm{BiPHP}^{2N}_N) + 10$ (`biCol_rand_le_biPHP`). In the quantum setting, we prove both the pure-$O(q)$ reduction at error $1/5$ (`biCol_quantum_le_biPHP_one_fifth`, via zero-qubit planted-shuffle mixtures and threshold repetition) and an unconditional $\varepsilon = 1/3$ reduction (`biCol_quantum_le_biPHP_one_third`) using Naimark dilation (`QuantumProtocol.verifyPred`) at additive cost $O(\log N)$ qubits, which yields `biPHP_quantum_lower_bound` unconditionally at error $1/3$ for all $m \ge 1$.
