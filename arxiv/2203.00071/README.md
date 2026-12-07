# A graph related to the sum of element orders of a finite group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"* (`arXiv:2203.00071v1`).

## Formalization Notes

**Paper**: Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*, `arXiv:2203.00071v1` (https://arxiv.org/abs/2203.00071).

- **Standing conventions**: Section 1 (`main.tex:86`) explicitly stipulates: *"To avoid the generation of a $\psi$-divisibility graph isomorphic to the null graph, we work only with non-trivial finite groups even though we always omit to write `non-trivial`."* Accordingly, `[Nontrivial G]` is stated explicitly whenever nonemptiness of $V(\psi_G) = L(G) \setminus \{\{1\}\}$ is required—specifically in Proposition 2.2 (`main.tex:114`; `psiDivisibilityGraph_eq_top_iff`, `psiDivisibilityGraph_eq_top_iff_isCyclic_and_prime`), Theorem 2.10 (`main.tex:714`; `isPsiDivisible_iff_exists_isUniversal`, `isPsiDivisible_iff_exists_singleton_dominatingSet`, `isPsiDivisible_iff_dominationNumber_eq_one`), Corollary 2.11 (`main.tex:727-732`; `tfae_isPsiDivisible_commGroup`, `exists_isUniversal_psiDivisibilityGraph_commGroup_iff`), and the disconnectedness converse (`main.tex:612`; `not_connected_psiDivisibilityGraph_iff`), since when $|G| = 1$ the vertex type `PsiVertex G` is empty (making `psiDivisibilityGraph G = ⊤` vacuously true while $1$ is not prime, and `Group.IsPsiDivisible G` true while no vertex exists to be universal). Likewise, two-prime cyclic factorizations $C_{p^\alpha q^\beta}$ in Proposition 2.4 (`main.tex:166`), Proposition 2.5 (`main.tex:236-242`), and Corollary 2.8 (`main.tex:614-620`) explicitly require distinct primes $p \ne q$.
- **Proposition 2.5(ii) (`main.tex:236-243`, proof `main.tex:323`, Figure 3 `main.tex:324-437`) and Corollary 2.6 (`main.tex:556`, proof `main.tex:571-574`)**: In the reverse direction of Proposition 2.5(ii) for $G \cong C_{p^2 q^2}$ (and the $C_{p^2 q^2}$ girth sub-case in the proof of Corollary 2.6), absence of the edge $C_{pq} C_{p^2 q^2}$—which would otherwise form the triangle $(C_p, C_{pq}, C_{p^2 q^2})$—requires that $\psi(p) \mid \psi(q^2)$ and $\psi(q) \mid \psi(p^2)$ do not hold simultaneously (`not_isBipartite_c_p2q2_of_mutual_dvd`). We formalize both the unconditional exact characterizations without unproved number-theoretic assumptions (`isBipartite_psiDivisibilityGraph_iff`, `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff`, `egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual`, together with the forward implication `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp` and Corollary 2.6 `egirth_psiDivisibilityGraph_mem` / `girth_psiDivisibilityGraph_mem`) and the conditional characterizations taking `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture` as an explicit hypothesis, as well as the logical equivalence `forall_zmod_literal_bipartite_iff_noMutualDvd`.

## Conditional Hypotheses

- `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture` (defined in `PaperLib.GroupTheory.ElementOrderSum.Divisibility`): states that no primes $p, q$ satisfy both $\psi(p) \mid \psi(q^2)$ and $\psi(q) \mid \psi(p^2)$. Passed as an explicit `: Prop` hypothesis (not a kernel axiom) to the conditional literal variants `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd` (`Bipartite.lean`) and `egirth_psiDivisibilityGraph_p2q2_of_noMutualDvd` (`Girth.lean`), and shown equivalent to the literal four-branch bipartiteness statement across all `Multiplicative (ZMod n)` in `forall_zmod_literal_bipartite_iff_noMutualDvd`. All unconditional characterizations and main theorems compile without this hypothesis under standard Lean axioms.

## Source & Attribution

- **Title**: *A graph related to the sum of element orders of a finite group*
- **Author(s)**: Mihai-Silviu Lazorec
- **Copyright**: Copyright © 2022 Mihai-Silviu Lazorec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00071 (`arXiv:2203.00071v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2203_00071/` live in `namespace Papers.arxiv_2203_00071` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Empirical prime-pair search remark (`main.tex:162`)**: For the computational remark on the first $10^4$ primes in Section 2, representative prime-pair witnesses `(2, 5)`, `(3, 7)` (negative witness for `(P_1)`), `(151, 33469)` (`holdsP1_151_33469`), `(2, 7)` (`holdsP2_and_holdsP3_two_seven`), and `(7, 2)` (`holdsP3_seven_two`) are proved in `Defs.lean` rather than reproducing a $10^4$-prime enumeration table.

## Module Map

- `PaperLib/GroupTheory/ElementOrderSum/Divisibility.lean` (upstream `PaperLib`): Reusable element-order sum divisibility results (`Monoid.elementOrderSum_prod_eq_mul_iff`, `Nat.Prime.cyclicElementOrderSum_pow_dvd_iff`, `Nat.Prime.coprime_cyclicElementOrderSum_pow`), the predicate `Group.IsPsiDivisible` with characterizations for finite commutative groups and subgroup-hereditary $\psi$-divisibility (`Group.isPsiDivisible_iff_isCyclic_and_squarefree`, `Group.forall_subgroup_isPsiDivisible_iff`), and `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`.
- `Papers/arxiv_2203_00071/Defs.lean`: Definition of the $\psi$-divisibility graph `psiDivisibilityGraph` on `PsiVertex G`, cyclic divisor model `cyclicDivisorPsiGraph` and isomorphism `cyclicPsiDivisibilityGraphIso`, Theorem 1.1 (`main.tex:84`), Lemma 2.1 (`main.tex:94-100`), Proposition 2.2 (`main.tex:114`), Proposition 2.3 (`main.tex:123-128`), divisibility conditions `HoldsP1`–`HoldsP3` (`main.tex:141-161`), and prime-pair witnesses (`main.tex:162`).
- `Papers/arxiv_2203_00071/Cycles.lean`: Proposition 2.4 (`main.tex:166`) and Figure 1 (`main.tex:175-232`) ($\psi_G$ is isomorphic to a cycle graph if and only if $G \cong C_{p^2 q^2}$ with $p \ne q$ and `¬ HoldsP1 p q`, via `psiDivisibilityGraphCP2Q2IsoCycle8`).
- `Papers/arxiv_2203_00071/Bipartite.lean`: Proposition 2.5 (`main.tex:236-243`), Figures 2–4 (`main.tex:248-552`), and the non-isomorphic group witness $\psi_{C_{2^{12}}} \simeq_g \psi_{C_{3^{12}}}$ with $C_{2^{12}} \not\cong C_{3^{12}}$ (`main.tex:554`).
- `Papers/arxiv_2203_00071/Girth.lean`: Corollary 2.6 (`main.tex:556`; $\mathrm{egirth}(\psi_G) \in \{3, 4, 8, \top\}$, $\mathrm{girth}(\psi_G) \in \{0, 3, 4, 8\}$), sub-case girth formulas, forest classification `isAcyclic_psiDivisibilityGraph_iff`, and concrete cyclic witnesses attaining each girth value.
- `Papers/arxiv_2203_00071/Connectivity.lean`: Isolated-vertex criterion and $n \in \{1, 2, 3\}$ prime-power cases (`main.tex:578`), Theorem 2.7(i)–(ii) (`main.tex:580-585`), and full converses (`main.tex:612`).
- `Papers/arxiv_2203_00071/Trees.lean`: Corollary 2.8 (`main.tex:614-620`) and Figure 5 (`main.tex:631-682`), diameter-2 theorem for squarefree cyclic groups with $|\pi(G)| \ge 2$ (`main.tex:688`), diameter-4 theorem for Figure 5 (`main.tex:688`), diameter-3 theorem for $C_{p^2 q}$ with $\psi(p) \mid \psi(q)$ (`main.tex:688`), and concrete cyclic witnesses.
- `Papers/arxiv_2203_00071/PlanarityUniversal.lean`: Proposition 2.9 (`main.tex:692`; non-planarity of $\psi_G$ when $|\pi(G)| \ge 4$ via `SimpleGraph.IsTopologicallyPlanar`), clique-number bound $|\pi(G)| \le \omega(\psi_G)$ (`main.tex:706`), Theorem 2.10 (`main.tex:714`), domination-number reformulation $\gamma(\psi_G) = 1$ (`main.tex:725`), and Corollary 2.11 (`main.tex:727-732`).
