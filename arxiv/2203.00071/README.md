# A graph related to the sum of element orders of a finite group

Lean 4 formalization of Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"* (`arXiv:2203.00071v1`).

## Formalization Notes

**Paper**: Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*, `arXiv:2203.00071v1` (https://arxiv.org/abs/2203.00071).

- **Standing conventions**: Following Section 1 and Section 2 of the paper, nontriviality `[Nontrivial G]` is stated explicitly whenever nonemptiness of the vertex set $V(\psi_G) = L(G) \setminus \{\{1\}\}$ is required, and two-prime cyclic factorizations $C_{p^\alpha q^\beta}$ explicitly require distinct primes $p \ne q$.
- **Proposition 2.5(ii) and Corollary 2.6 (`Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`)**: In the reverse direction of Proposition 2.5(ii) for $G \cong C_{p^2 q^2}$ (and the $C_{p^2 q^2}$ girth sub-case in the proof of Corollary 2.6), absence of the edge $C_{pq} C_{p^2 q^2}$—which would otherwise form the triangle $(C_p, C_{pq}, C_{p^2 q^2})$—requires that $\psi(p) \mid \psi(q^2)$ and $\psi(q) \mid \psi(p^2)$ do not hold simultaneously (`Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture` in `PaperLib.GroupTheory.ElementOrderSum.Divisibility`). We formalize both the unconditional exact characterizations without unproved number-theoretic assumptions (`isBipartite_psiDivisibilityGraph_iff`, `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff`, `egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual`, together with the forward implication `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp` and Corollary 2.6 `egirth_psiDivisibilityGraph_mem` / `girth_psiDivisibilityGraph_mem`) and the conditional characterizations taking `(hnoMutual : Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture)` as an explicit hypothesis (`exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd`, `egirth_psiDivisibilityGraph_p2q2_of_noMutualDvd`), as well as the equivalence `forall_zmod_literal_bipartite_iff_noMutualDvd`.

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

- **Empirical prime-pair search remark**: For the computational remark on the first $10^4$ primes in Section 2, representative prime-pair witnesses `(2, 5)`, `(3, 7)` (negative witness for `(P_1)`), `(151, 33469)` (`holdsP1_151_33469`), `(2, 7)` (`holdsP2_and_holdsP3_two_seven`), and `(7, 2)` (`holdsP3_seven_two`) are proved in `Defs.lean` rather than reproducing a $10^4$-prime enumeration table.

## Module Map

- `PaperLib/GroupTheory/ElementOrderSum/Divisibility.lean`: Reusable element-order sum divisibility results (`Monoid.elementOrderSum_prod_eq_mul_iff`, `Nat.Prime.cyclicElementOrderSum_pow_dvd_iff`, `Nat.Prime.coprime_cyclicElementOrderSum_pow`), the predicate `Group.IsPsiDivisible` with characterizations for finite commutative groups and subgroup-hereditary $\psi$-divisibility (`Group.isPsiDivisible_iff_isCyclic_and_squarefree`, `Group.forall_subgroup_isPsiDivisible_iff`), and `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`.
- `Papers/arxiv_2203_00071/Defs.lean`: Definition of the $\psi$-divisibility graph `psiDivisibilityGraph` on `PsiVertex G`, cyclic divisor model `cyclicDivisorPsiGraph` and isomorphism `cyclicPsiDivisibilityGraphIso`, Theorem 1.1, Lemma 2.1, Proposition 2.2 (completeness), Proposition 2.3 (vertex degrees in $C_{p^\alpha}$ and Sylow vertices in $C_n$), divisibility conditions `HoldsP1`–`HoldsP3`, and prime-pair witnesses.
- `Papers/arxiv_2203_00071/Cycles.lean`: Proposition 2.4 and Figure 1 ($\psi_G$ is isomorphic to a cycle graph if and only if $G \cong C_{p^2 q^2}$ with `¬ HoldsP1 p q`, via an explicit 8-cycle isomorphism `psiDivisibilityGraphCP2Q2IsoCycle8`).
- `Papers/arxiv_2203_00071/Bipartite.lean`: Proposition 2.5, Figures 2–4, and the non-isomorphic group witness $\psi_{C_{2^{12}}} \simeq_g \psi_{C_{3^{12}}}$ with $C_{2^{12}} \not\cong C_{3^{12}}$.
- `Papers/arxiv_2203_00071/Girth.lean`: Corollary 2.6 ($\mathrm{egirth}(\psi_G) \in \{3, 4, 8, \top\}$, $\mathrm{girth}(\psi_G) \in \{0, 3, 4, 8\}$), sub-case girth formulas, forest classification `isAcyclic_psiDivisibilityGraph_iff`, and concrete cyclic witnesses attaining each girth value.
- `Papers/arxiv_2203_00071/Connectivity.lean`: Isolated-vertex criterion and $n \in \{1, 2, 3\}$ prime-power cases, Theorem 2.7(i) (connectedness and $2 \le \mathrm{diam}(\psi_G) \le 4$ when $|\pi(G)| \ge 2$), Theorem 2.7(ii) (disconnectedness and component count $k(\psi_G) = 1 + |I(V(\psi_G))|$ for $C_{p^n}$, $n \ge 4$), and full converses.
- `Papers/arxiv_2203_00071/Trees.lean`: Corollary 2.8 and Figure 5 (tree classification `isTree_psiDivisibilityGraph_iff` and explicit path/subdivided-claw models), diameter-2 theorem for squarefree cyclic groups with $|\pi(G)| \ge 2$, diameter-4 theorem for Figure 5, diameter-3 theorem for $C_{p^2 q}$ with $\psi(p) \mid \psi(q)$, and concrete cyclic witnesses.
- `Papers/arxiv_2203_00071/PlanarityUniversal.lean`: Proposition 2.9 (non-planarity of $\psi_G$ when $|\pi(G)| \ge 4$ via `SimpleGraph.IsTopologicallyPlanar`), clique-number bound $|\pi(G)| \le \omega(\psi_G)$, Theorem 2.10 ($\psi$-divisibility iff $\psi_G$ has a universal vertex), domination-number reformulation $\gamma(\psi_G) = 1$, and Corollary 2.11.
- `Papers/arxiv_2203_00071.lean`: Umbrella module re-exporting all modules of `Papers.arxiv_2203_00071`.
