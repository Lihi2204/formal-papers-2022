# PERIDOT Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Euchner and Christian Senger, *PERIDOT Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations* (`arXiv:2204.00301v1`).

## Formalization Notes

1. **Quantifier order in Definition 1**
   - **Source statement**: Definition 1 writes that a set $P$ of cyclic permutations with orbit $Z_q$ is a $(q, l)$-proper set for $l \in \mathbb{N}_0$, $l < q$, if and only if
     $$\forall (u, v) \in Z_q^2\ \forall \beta \in \mathbb{N},\ \beta \le l\ \exists_{\le 1} \sigma \in P:\ v = \sigma^\beta[u],$$
     placing $\forall \beta \le l$ outside $\exists_{\le 1} \sigma \in P$ (so uniqueness of $\sigma \in P$ is only required at the same step count $\beta$).
   - **Note**: With $\forall \beta$ outside $\exists_{\le 1} \sigma \in P$, distinct permutations $\sigma \ne \pi$ in $P$ may share elements in their $l$-follower sets $\Omega_l^\sigma(u) \cap \Omega_l^\pi(u) \ne \emptyset$ via different step counts $\beta_1 \ne \beta_2$. Consequently, Equation (1) and Theorem 1 do not hold for the literal single-$\beta$ condition.
   - **Counterexample**: Take $q = 7$, $l = 3$, and $P = \{\omega_1, \omega_2, \omega_3\}$ on $\mathbb{Z}_7$ (`errata73Set` in `Papers/arxiv_2204_00301/UpperBound.lean`). Each $\omega_\Delta$ is a single $7$-cycle, and for fixed $(u, v) \in \mathbb{Z}_7^2$ and fixed $\beta \in \{1, 2, 3\}$, the equation $u + \beta \Delta \equiv v \pmod 7$ has a unique solution $\Delta \in \mathbb{Z}_7$ because $\gcd(\beta, 7) = 1$, so $P$ satisfies the literal single-$\beta$ predicate `IsSameStepProperSet 7 3 errata73Set` (`isSameStepProperSet_errata73Set`). However, $|P| = 3 > \lfloor (7 - 1) / 3 \rfloor = 2$ (`card_errata73Set`), violating Theorem 1 (`not_isProperSet_errata73Set`).
   - **Formalization resolution**: In `Papers/arxiv_2204_00301/Basic.lean`, `IsProperSet` quantifies $\exists \beta \in \{1, \ldots, l\}$ inside the uniqueness condition (`(∃ β, 1 ≤ β ∧ β ≤ l ∧ (σ ^ β) u = v) → (∃ β, 1 ≤ β ∧ β ≤ l ∧ (π ^ β) u = v) → σ = π`), matching the operational explanation following Definition 1, Equation (1), and the proof of Theorem 2. The literal single-$\beta$ predicate is preserved alongside it as `IsSameStepProperSet` to state and prove the $(7, 3)$ counterexample.

## Source & Attribution

- **Title**: *PERIDOT Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations*
- **Author(s)**: Florian Euchner, Christian Senger
- **Copyright**: Copyright © 2022 Florian Euchner, Christian Senger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00301 (`arXiv:2204.00301v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, propositions, equations, and worked examples in `arXiv:2204.00301v1` are formalized in `Papers.arxiv_2204_00301` and verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Definitions & Follower-Set Equivalence (Sections I–II)**: `l`-follower sets $\Omega_l^\sigma(u)$ (`followerSet`), $(q, l)$-proper sets (`IsProperSet`), quasiperfect and perfect proper sets (`IsQuasiperfect`, `IsPerfect`), modular arithmetic progression permutations $\omega_\Delta$, $\sigma_{\mathrm{inc}}$, $\sigma_{\mathrm{dec}}$ (`arithPerm`, `incPerm`, `decPerm`), single-cycle characterization $\gcd(\Delta, q) = 1$, and equivalence between $(q, l)$-properness and pairwise disjointness of $l$-follower sets (`isProperSet_iff_pairwiseDisjoint_followerSet`).
- **Cardinality Upper Bound & Examples 1–3 (Sections I–II)**: Follower-set union cardinality $|P| l \le q - 1$ and Theorem 1 upper bound $|P| \le \lfloor (q - 1) / l \rfloor$ for $1 \le l$ (`card_le_of_isProperSet`), the incrementing/decrementing pair for $q \ge 3$ and $q = 7$ (Example 1), the $q - 1$ nonzero modular translations for prime $q$ and edge-disjoint directed Hamiltonian cycle characterization for $l = 1$ (Example 2), and the quasiperfect $(8, 2)$-proper set of size $3$ with transition paths from $u = 4$ to $v = 7$ (Example 3, Figure 2(c), Figure 3).
- **Quasiperfect Construction (Section III, Theorem 2)**: Coprimality $\gcd(1 + i l, p l) = 1$ for prime $p$, $l \mid (p - 1)$, $0 \le i < p$, $i \ne (p - 1) / l$ (`coprime_one_add_mul_of_prime_dvd`), cardinality $|P| = p - 1$ (`card_quasiperfectSet`), $(p l, l)$-properness (`isProperSet_quasiperfectSet`), quasiperfectness (`isQuasiperfect_quasiperfectSet`), and exact characterization of perfection $l = 1$ (`isPerfect_quasiperfectSet_iff`).
- **Multi-Transmitter Recovery, Viterbi Example & Sigfox Parameters (Sections IV–V)**: Modular step recovery $\Delta^{-1}(v - u) \bmod q$ (`recoverModularStep`), packet erasure channel step probabilities $P_\beta = (1 - \varepsilon)\varepsilon^{\beta - 1}$ (`pecStepProb`) with geometric normalization and strict monotonicity, multi-transmitter state-space cardinality $q^d$ (`card_multiTxState`) and unique transmitter/step identification (`unique_transmitter_and_step_of_isProperSet`), Examples 4–6 (`exampleKnown_unique_in_quasiperfect`, `exampleUnknown_steps`, `exampleCollision_viterbi`), and the 38-bit Sigfox parameters $l = 50$, $p = 5\,497\,554\,151$ (`sigfox_construction_valid`).
- **Scope Note**: Introductory citations to Walecki's and Tillson's Hamiltonian decompositions of complete directed graphs for general $q \notin \{1, 2, 4, 6\}$ (Example 2) and empirical hardware energy/throughput comparisons in Section V are background context and not claimed as formal theorems in the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2204_00301.lean`](Papers/arxiv_2204_00301/) | Root umbrella module re-exporting all submodules |
| [`Papers/arxiv_2204_00301/Basic.lean`](Papers/arxiv_2204_00301/Basic.lean) | Core definitions (`followerSet`, `IsProperSet`, `IsQuasiperfect`, `IsPerfect`, `arithPerm`, `incPerm`, `decPerm`), cycle criteria, and Equation (1) |
| [`Papers/arxiv_2204_00301/UpperBound.lean`](Papers/arxiv_2204_00301/UpperBound.lean) | Equation (2), Theorem 1 (`card_le_of_isProperSet`), Examples 1–3, and the `(7, 3)` single-`β` counterexample |
| [`Papers/arxiv_2204_00301/Construction.lean`](Papers/arxiv_2204_00301/Construction.lean) | Theorem 2 (`quasiperfectIncrements`, `quasiperfectSet`, `isQuasiperfect_quasiperfectSet`, `isPerfect_quasiperfectSet_iff`), Example 4 uniqueness, and Section V Sigfox parameters |
| [`Papers/arxiv_2204_00301/MultiTransmitter.lean`](Papers/arxiv_2204_00301/MultiTransmitter.lean) | Equation (7) (`recoverModularStep`), PEC step probabilities (`pecStepProb`), multi-device identification (`unique_transmitter_and_step_of_isProperSet`), and Examples 4–6 |
| `## Formalization Notes` | Statement discrepancy note and compiling counterexample for Definition 1 |
