# Formalization of `arXiv:2210.11412v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or supersets*
- **Author(s)**: Nizar El Idrissi, Samir Kabbaj
- **Copyright**: Copyright © 2023 Nizar El Idrissi, Samir Kabbaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11412 (`arXiv:2210.11412v2`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes all definitions, lemmas, propositions, corollaries, examples, and remarks in the compiled LaTeX source `article.tex` (`arXiv:2210.11412v2`, 2023), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open-conjecture hypotheses.

All declarations live inside `namespace Papers.arxiv_2210_11412` and reuse the shared forward-orbit definitions `Dynamics.forwardOrbit` and `Dynamics.singlePreperiodicSet`. Five compiled statement or proof-step discrepancies were identified during formalization (in Sections 4.2, 5.1, 5.2, 6.2, and 7.3); each is documented in [Formalization Notes](#formalization-notes) together with a Lean counterexample on the paper's domain and a sharp repaired characterization.

## Section-to-Module Map

| Paper section (`article.tex`) | Lean module | Main topics |
| :--- | :--- | :--- |
| Sections 1, 2, 3.1 (lines 168–314) | `Papers/arxiv_2210_11412/Basic.lean` | External/internal $k$-quasi-invariance, nonempty finite subsets and closed intervals, elementary discrete forward-orbit lemmas, orbit conjugations, cofinite orbits, and the `Option ℕ` shift counterexample |
| Sections 3.2, 3.3 (lines 315–432) | `Papers/arxiv_2210_11412/OrbitIntersection.lean` | Joint intersection domain $D_\phi$, minimal hitting times $m^z_a$, nearest joint-orbit intersection map $\xi_\phi$, and maps with pairwise intersecting infinite orbits $\widetilde{P}(\phi)$ |
| Section 4 (lines 433–470) | `Papers/arxiv_2210_11412/InvariantSets.lean` | Preservation of all finite subsets of size $\ge k$ and of all finite closed intervals of size $\ge k$ in $\mathbb{N}$ (including the $k \ge 2$ left-boundary counterexample and exact characterization) |
| Section 5.1 (lines 477–523) | `Papers/arxiv_2210_11412/QuasiInvariantSets.lean` | Internal 1-quasi-invariance of all nonempty finite subsets when $\lvert I \rvert \ge 3$, repaired Case 1 selector, Case 2 3-cycle family, fixed-point remarks, and `Fin 3` counterexample |
| Section 5.2 (lines 524–608) | `Papers/arxiv_2210_11412/QuasiInvariantIntervals.lean` | Internal 1-quasi-invariance of all finite closed intervals in $\mathbb{N}$, descending propagation, three-case characterization with repaired Case 3 selector, and the strict-escape corollary |
| Section 6 (lines 618–724) | `Papers/arxiv_2210_11412/InvariantSupersets.lean` | Finite invariant supersets on arbitrary $I$, maximum-element constraint on $\mathbb{N}$, closed-interval superset refinement, and Section 6.2 remark analysis |
| Sections 7.1, 7.2, 7.3 (lines 749–878) | `Papers/arxiv_2210_11412/QuasiInvariantSupersets.lean` | Properties $P_1(\phi, G, u)$ and $P_2(\phi, G, u)$, orbit-prefix decompositions, equivalence of $\exists G, v, P_1(\beta, G, v)$ with $\widetilde{P}(\beta)$, and sufficient condition for $P_2$ |
| Sections 7.3, 7.4 (lines 879–1005) | `Papers/arxiv_2210_11412/OrbitOrder.lean` | Orbit preorder $\preceq_\phi$, seven-way and general existential characterizations of $P_2$, cofinite-orbit equivalences, explicit full-orbit construction, alternating-parity shift example, and indivisibility of $P_2$-triples |

## Building

```bash
lake build
```

## Formalization Notes

The following notes record five discrepancies between the compiled LaTeX source `article.tex` (`arXiv:2210.11412v2`, 2023) and the corresponding mathematical statements under the paper's standing assumptions. Every item below is accompanied by a compiling Lean 4 counterexample on the paper's domain and a sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 4.2, Proposition 4.2 (lines 459–468)

- **Compiled statement**: For every natural number $k \ge 1$, if $\alpha : \mathbb{N} \to \mathbb{N}$ satisfies $\alpha([\![a, b]\!]) \subseteq [\![a, b]\!]$ for every closed interval $[\![a, b]\!] \in \mathrm{Int}_{\omega, k^+}(\mathbb{N})$ of cardinality at least $k$, then $\alpha = \mathrm{id}$.
- **Discrepancy**: In the proof (line 467), the case $\alpha(a) > a$ tests $\alpha$ on the interval $[\![a - k + 1, a]\!]$, whose left endpoint $a - k + 1$ lies outside $\mathbb{N}$ whenever $a < k - 1$. In fact, every interval $[\![a, b]\!] \subseteq \mathbb{N}$ of cardinality at least $k$ satisfies $b \ge k - 1$, so values of $\alpha$ on $[0, k - 2]$ can increase up to $k - 1$ without escaping any interval of length at least $k$.
- **Lean counterexample**: `Papers.arxiv_2210_11412.leftShiftZero` ($0 \mapsto 1$, $n + 1 \mapsto n + 1$), proved in `Papers/arxiv_2210_11412/InvariantSets.lean` (`prop4_2_counterexample`, `prop4_2_counterexample_natInterval`), preserves every closed interval in $\mathbb{N}$ of cardinality at least $k$ for every $k \ge 2$ while $\mathrm{leftShiftZero} \neq \mathrm{id}$.
- **Repaired characterization**: For $k = 1$, $\alpha = \mathrm{id}$ holds sharply (`eq_id_of_forall_mapsTo_Icc_card_ge_one`, `forall_mapsTo_natInterval_card_ge_one_iff_eq_id`). For general $k \ge 1$, preserving all intervals of cardinality at least $k$ is equivalent to $\forall x \in \mathbb{N}, x \le \alpha(x) \le \max(x, k - 1)$ (`forall_mapsTo_Icc_card_ge_iff`, `forall_mapsTo_Icc_card_ge_iff_lt_and_ge`, `forall_mapsTo_natInterval_card_ge_iff`).

---

### 2. Section 5.1, Proposition 5.1, Case 1 selector formula (lines 491–493)

- **Compiled statement**: In Case 1, there exist $(a, b, c) \in I^3$ with $\beta(a) = b$, $\beta(b) = c$, and $\beta(x) = x$ for $x \notin \{a, b\}$, and the selector $w : \mathcal{P}_{\omega,*}(I) \to I$ satisfies $w(I^*) = b$ whenever $\{a, b\} \subseteq I^*$ or $(a \notin I^* \land b \in I^*)$, and $w(I^*) = a$ whenever $a \in I^* \land b \notin I^*$.
- **Discrepancy**: The map classification for $\beta$ and all six branches of Case 2 hold as stated, but the Case 1 branches assigning $w(I^*) = b$ omit the condition $c \notin I^*$. Whenever $c \in I^*$ (for instance $I^* = \{a, b, c\}$ with distinct $a, b, c$, or when $b = c$, or when $\beta = \mathrm{id}$), the subset $I^*$ is already $\beta$-invariant, so $w(I^*)$ may be any element of $I^*$ rather than $b$.
- **Lean counterexample**: On `Fin 3` ($\lvert \mathrm{Fin}\, 3 \rvert = 3 \ge 3$), `finThreeChain` ($0 \mapsto 1$, $1 \mapsto 2$, $2 \mapsto 2$) together with `finThreeChainWitness` (sending `Finset.univ` to $0$ rather than $1$) satisfies every hypothesis of Proposition 5.1 yet violates both the literal Case 1 formula on `Finset.univ` (for every Case 1 parametrization $(a, b, c)$ of `finThreeChain`) and Case 2 (`prop5_1_case1_w_counterexample` in `Papers/arxiv_2210_11412/QuasiInvariantSets.lean`).
- **Repaired characterization**: Requiring $a \in I^* \land b \notin I^* \implies w(I^*) = a$ and $b \in I^* \land c \notin I^* \implies w(I^*) = b$ yields an exact necessary and sufficient characterization (`IsFinsetQuasiInvariantCase1`, `forall_intOneQuasiInvariant_finset_iff`).

---

### 3. Section 5.2, Proposition 5.2 Case 3 and Unlabelled Corollary (lines 539–540, 589, 594–603)

### 3a. Case 3 selector formula in Proposition 5.2 (lines 539–540, 589)

- **Compiled statement**: In Case 3, where $\beta(b_{n^*+1}) > b_{n^*+2}$ and $b_{m-1} \le \beta(b_m) < b_m$ for $m \ge n^* + 2$, the statement (line 540) and proof (line 589, claiming "the same necessary and sufficient form of the function $w$") reuse the Case 2 formula for $w$, putting $n \in [\![0, n^*]\!]$ in the right-escape branch ($\beta(b_n) > b$) and $n \in [\![n^*+1, l]\!]$ in the left-escape branch ($\beta(b_n) < a$). (In addition, $\beta(b_{n^*+1}) > b_{n^*+2}$ requires $n^* + 2 \le l$ when $l < \infty$.)
- **Discrepancy**: Because $\beta(b_{n^*+1}) > b_{n^*+2} > b_{n^*+1}$, the turning point $b_{n^*+1}$ escapes to the right rather than the left. Leaving index $n^* + 1$ out of the right-escape branch leaves $w([\![a, b]\!])$ unconstrained on intervals such as $[\![b_{n^*+1}, b_{n^*+2}]\!]$, making the sufficiency direction false.
- **Lean counterexample**: `case3JumpMap` ($0 \mapsto 2$, $n + 1 \mapsto n$) has every $n \in \mathbb{N}$ non-fixed ($b_n = n$) and satisfies the Case 3 map inequalities at $n^* = -1$ ($k = 0$), while `case3BadWitness` (sending $[\![0, 1]\!] \mapsto 1$ and every other interval to its minimum) satisfies the literal Case 3 formula on line 540 yet fails $\beta([\![0, 1]\!] \setminus \{1\}) \subseteq [\![0, 1]\!]$ (`prop5_2_case3_sufficiency_counterexample` in `Papers/arxiv_2210_11412/QuasiInvariantIntervals.lean`).
- **Repaired characterization**: Moving index $k = n^* + 1$ into the right-escape branch ($n \le k$, $\beta(b_n) > b$) and restricting the left-escape branch to $n > k$ ($\beta(b_n) < a$), together with $((k + 1 : \mathbb{N}) : \mathbb{N}\infty) < N$, gives the sharp necessary and sufficient characterization (`IsNatIntervalQuasiInvariantCase3`, `forall_intOneQuasiInvariant_natInterval_iff`).

### 3b. Vacuity of Case 2 in the unlabelled Corollary (lines 594–603)

- **Compiled statement**: Under the strict condition $\beta(w([\![a, b]\!])) \notin [\![a, b]\!]$ for all $[\![a, b]\!] \in \mathrm{Int}_{\omega,*}(\mathbb{N})$, the Corollary lists Case 1 ($\beta(n) = n + 1$, $w([\![a, b]\!]) = b$) and Case 2 ($\beta(n) = n + 1$ for $n < n^*$, $\beta(n^*) = u \neq n^*$, $\beta(n) = n - 1$ for $n > n^*$, with $w$ partially specified for $b \le n^*$ and $a \ge n^* + 1$).
- **Discrepancy**: Every map $\beta$ described in Case 2 leaves the finite closed interval $[\![0, \max(n^* + 1, u)]\!]$ invariant, so no selector $w$ can satisfy $\beta(w([\![0, \max(n^* + 1, u)]\!])) \notin [\![0, \max(n^* + 1, u)]\!]$. Thus Case 2 is empty under the Corollary's hypotheses.
- **Lean proof and sharp characterization**: `not_forall_strict_intOneQuasiInvariant_of_corollary_case2` proves that no Case 2 map admits a strict-escape selector, and `forall_strict_intOneQuasiInvariant_natInterval_iff` proves that Case 1 ($\beta = \mathrm{Nat.succ}$, $w([\![a, b]\!]) = b$) is the unique necessary and sufficient solution (`Papers/arxiv_2210_11412/QuasiInvariantIntervals.lean`).

---

### 4. Section 6.2, unlabelled Remark (lines 678–683)

- **Compiled statement**: If $\alpha : \mathbb{N} \to \mathbb{N}$ is bijective and $(\alpha, G)$ with $G : \mathcal{P}_{\omega,*}(\mathbb{N}) \to \mathcal{P}_{\omega,*}(\mathbb{N})$ satisfies $I^* \subseteq G(I^*)$, $\alpha(G(I^*)) \subseteq G(I^*)$, and $\max(G(I^*)) \in \alpha(I^*)$ for all $I^*$, then setting $\beta = \mathrm{succ}$, $\phi = \beta \circ \alpha$, and choosing $u(I^*) \in I^*$ with $\alpha(u(I^*)) = \max(G(I^*))$ yields $P_2(\phi, G, u)$, from which Proposition 7.7 implies $\alpha = \mathrm{id}$.
- **Discrepancy**: The conclusion $\alpha = \mathrm{id}$ holds (in fact for any injective $\alpha$, as already noted on line 666 and proved in `eq_id_of_injective_of_forall_invariant_superset_max` and `eq_id_of_bijective_of_forall_invariant_superset_max`). However, the intermediate claim that $P_2(\mathrm{succ} \circ \alpha, G, u)$ holds for general finite-subset-valued $G$ fails when $G(I^*)$ has gaps.
- **Lean counterexample**: Taking $\alpha = \mathrm{id}$, $G(I^*) = I^*$, and $u(I^*) = \max(I^*)$ satisfies all hypotheses of the remark, yet at $I^* = \{0, 2\}$ one has $u(\{0, 2\}) = 2$ and $(\mathrm{succ} \circ \mathrm{id})(0) = 1 \notin \{0, 2\}$ (`remark6_1_not_P2_counterexample` in `Papers/arxiv_2210_11412/InvariantSupersets.lean`).
- **Repaired derivation**: When $G$ takes values in finite closed intervals (`G : NonemptyFinset ℕ → NatInterval`), $P_2(\mathrm{succ} \circ \alpha, G, u)$ does hold (`forall_interval_P2_succ_comp_of_injective` in `InvariantSupersets.lean`) and Proposition 7.7 yields $\alpha = \mathrm{id}$ (`eq_id_of_bijective_of_interval_max_via_irreducibility` in `OrbitOrder.lean`).

---

### 5. Section 7.3, unlabelled Definition of $\preceq_\phi$ (lines 879–882) and Lemma 7.3 (lines 924–929)

- **Compiled statements**:
  1. Unlabelled Definition (lines 879–882): for any set $I$ and self-map $\phi : I \to I$, the relation $a \preceq_\phi b \iff b \in \mathcal{O}^+_\phi(a)$ is called a partial order on $I$.
  2. Lemma 7.3 (lines 924–929): for any set $I$ and $\phi : I \to I$, if $\exists a \in I, \mathcal{O}^+_\phi(a) = I$, then $\preceq_\phi$ is a total order on $I$.
- **Discrepancy**: For an arbitrary self-map $\phi : I \to I$, $\preceq_\phi$ is always reflexive and transitive (a preorder), and when $\mathcal{O}^+_\phi(a) = I$ it is always a total preorder. However, antisymmetry fails whenever $\phi$ has a periodic cycle of length at least $2$, because two distinct points in the same cycle lie in each other's forward orbits.
- **Lean counterexample**: On `Fin 2`, the transposition `finTwoSwap` ($0 \mapsto 1$, $1 \mapsto 0$) satisfies $\mathcal{O}^+_{\mathrm{finTwoSwap}}(0) = \mathrm{Fin}\, 2$, yet $0 \preceq 1$ and $1 \preceq 0$ with $0 \neq 1$, so `orbitLE finTwoSwap` is not a partial order (`finTwoSwap_orbitLE_not_antisymm` in `Papers/arxiv_2210_11412/OrbitOrder.lean`).
- **Repaired statements**: `orbitLE φ` is always a preorder (`isPreorder_orbitLE`), is a partial order if and only if every periodic point of $\phi$ is a fixed point (`isPartialOrder_orbitLE_iff`, in particular whenever all orbits are infinite, `isPartialOrder_orbitLE_of_forall_infinite`), and under $\exists a, \mathcal{O}^+_\phi(a) = I$ is always a total preorder (`isTotal_orbitLE_of_forwardOrbit_eq_univ`) and a genuine total partial order whenever $I$ is infinite (`isTotalOrder_orbitLE_of_forwardOrbit_eq_univ`).
