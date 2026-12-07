# On the Shannon Capacity of Sums and Products of Graphs (`arXiv:2204.06853`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Schrijver's paper *On the Shannon capacity of sums and products of
graphs* (`arXiv:2204.06853`).

## Source & Attribution

- **Title:** On the Shannon capacity of sums and products of graphs
- **Author:** Alexander Schrijver
- **Copyright:** Copyright © 2022 Alexander Schrijver (retained under the Creative Commons license;
  no separate verbatim copyright string appears in the source LaTeX file).
- **Source:** [https://arxiv.org/abs/2204.06853](https://arxiv.org/abs/2204.06853)
  (`arXiv:2204.06853v1` / `arXiv:2204.06853`, `math.CO`, 2022-04-14).
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** This adapted work is provided as-is without warranties, as set forth
  in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice:** The Lean 4 formalization modules in
  `Papers/arxiv_2204_06853/` (and `Papers/arxiv_2204_06853.lean`), together with `README.md` and
  `## Formalization Notes`, are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement:** Alexander Schrijver has not reviewed or endorsed this adapted formalization.

## Mathematical Scope

All definitions, equations, and theorems in the compiled source preprint
(`main.tex`, Sections 1–4) are formalized unconditionally inside
`namespace Papers.arxiv_2204_06853` under standard Lean axioms.

Specifically, the formalization covers:
- **Section 1 (Introduction & Prerequisites):** Recalls of additivity of the independence number
  under disjoint sum, supermultiplicativity under strong product, Fekete's limit identity
  $\Theta(G) = \lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k}$,
  strong-product supermultiplicativity $\Theta(G \boxtimes H) \ge \Theta(G)\Theta(H)$, the power identity $\Theta(G^{\boxtimes n}) = \Theta(G)^n$, Lovász's evaluation $\Theta(C_5) = \sqrt{5}$ with
  $\alpha(C_5)^2 < \alpha(C_5 \boxtimes C_5)$, and Haemers's (1979) $27$-vertex Schläfli graph
  example satisfying $\Theta(G)\Theta(\overline{G}) < 27 \le \alpha(G \boxtimes \overline{G}) \le
  \Theta(G \boxtimes \overline{G})$, $\Theta(\overline{G}) < \vartheta(\overline{G})$, and
  $\Theta(G \oplus_g \overline{G}) > \Theta(G) + \Theta(\overline{G})$.
- **Section 2 (Shannon's Inequality — Theorem 1):** The binomial-inverse lower bound on
  $\alpha((G \oplus_g H)^{\boxtimes n})$ and Shannon's superadditivity theorem
  $\Theta(G \oplus_g H) \ge \Theta(G) + \Theta(H)$ for all finite simple graphs,
  together with the quadratic implication from
  $\Theta(G \boxtimes H) > \Theta(G)\Theta(H)$ to $\Theta(G \oplus_g H) > \Theta(G) + \Theta(H)$.
- **Section 3 (Product-Sum Equivalence — Theorem 2):** The cross-power upper bound
  $\Theta(G^{\boxtimes i} \boxtimes H^{\boxtimes j}) \le \Theta(G)^i \Theta(H)^j$, binomial
  bound $\alpha((G \oplus_g H)^{\boxtimes n}) \le (\Theta(G) + \Theta(H))^n$, and Schrijver's
  equivalence $\Theta(G \boxtimes H) > \Theta(G)\Theta(H) \iff \Theta(G \oplus_g H) > \Theta(G) +
  \Theta(H)$ (plus its equality counterpart, concrete $C_5$ equality witnesses, and the
  unconditional Schläfli strict-inequality witness).
- **Section 4 (Extension to Polynomials — Theorem 3):** Canonical realization of
  $p(G_1, \dots, G_n)$ for $p \in \mathbb{N}[x_1, \dots, x_n]$ as a finite disjoint union of
  indexed strong-product monomial graphs (`Papers.arxiv_2204_06853.monomialGraph` and
  `Papers.arxiv_2204_06853.polyGraph`), the general lower bound
  $p(\Theta(\underline{G})) \le \Theta(p(\underline{G}))$, downward closure of
  the equality set $\mathcal{P}$ (`Papers.arxiv_2204_06853.shannonEqualityPolys`, )
  under addition, nonzero multiplication on nonempty graphs,
  and powers, monomial generation, the multinomial independence bound, Theorem 3
  characterizing $\mathcal{P} = \mathbb{N}[x_1, \dots, x_n]$ via existence of a polynomial in
  $\mathcal{P}$ involving all $n$ variables, concrete $C_5$ equality and Schläfli non-equality
  witnesses, and an unconditional empty-vertex sharpness witness showing the nonemptiness hypothesis
  cannot be dropped.

## Module Structure

All paper declarations reside strictly inside `namespace Papers.arxiv_2204_06853`.

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Upstream) | `PaperLib.Combinatorics.SpectralGraph.ShannonPower` | `SimpleGraph.tendsto_indepNum_strongPow_rpow_shannonCapacity`, `SimpleGraph.shannonCapacity_mul_le_strongProd`, `SimpleGraph.shannonCapacity_strongPow`, `SimpleGraph.indepNum_sum_strongPow`, `SimpleGraph.shannonCapacity_cycleGraph_five` |
| Sections 1–2 | `Papers/arxiv_2204_06853/ShannonInequality.lean` | `indepNum_sum_eq_add`, `indepNum_mul_le_strongProd`, `shannonCapacity_mul_le_strongProd`, `shannonCapacity_strongPow`, `indepNum_sum_strongPow_ge_binomial_inv`, `shannonCapacity_add_ge`, `shannonCapacity_add_gt_of_strongProd_gt` |
| Section 1 (Haemers) | `Papers/arxiv_2204_06853/SchlafliWitness.lean` | `shannonCapacity_le_of_matrix_factorization`, `SchlafliLine`, `schlafliGraph`, `lovaszTheta_schlafliGraph_le_three`, `shannonCapacity_schlafliGraph_le_three`, `shannonCapacity_schlafliGraph_compl_le_seven`, `twenty_seven_le_indepNum_schlafliGraph_strongProd_compl`, `shannonCapacity_schlafliGraph_mul_lt_strongProd`, `shannonCapacity_lt_lovaszTheta_schlafliGraph_compl` |
| Section 3 | `Papers/arxiv_2204_06853/ProductSumEquiv.lean` | `shannonCapacity_strongPow_mul_strongPow_le`, `indepNum_sum_strongPow_le_add_pow`, `shannonCapacity_add_le_of_strongProd_le`, `shannonCapacity_strongProd_gt_iff_add_gt`, `shannonCapacity_strongProd_eq_iff_add_eq`, `shannonCapacity_schlafliGraph_add_gt` |
| Sections 1 & 4 (Monomials) | `Papers/arxiv_2204_06853/MonomialGraph.lean` | `monomialGraph`, `monomialGraphZeroIso`, `monomialGraphSingleIso`, `monomialGraphAddIso`, `monomialGraphSmulIso`, `monomialGraphStrongProdPiIso`, `nonempty_monomialGraph` |
| Sections 1 & 4 (Polynomials) | `Papers/arxiv_2204_06853/GraphPolynomial.lean` | `PolyGraphIdx`, `polyGraph`, `polyGraphAddIso`, `polyGraphMulIso`, `polyGraphPowIso`, `polyGraphStrongPowDecompIso`, `indepNum_polyGraph_strongPow` |
| Section 4 | `Papers/arxiv_2204_06853/PolynomialCapacity.lean` | `aeval_shannonCapacity_le_polyGraph`, `shannonEqualityPolys`, `mem_shannonEqualityPolys_left_of_add`, `mem_shannonEqualityPolys_left_of_mul`, `pow_mem_shannonEqualityPolys`, `shannonEqualityPolys_eq_univ_iff`, `shannonEqualityPolys_schlafli_pair_ne_univ`, `exists_shannonEqualityPolys_ne_univ_of_isEmpty` |
| Umbrella | `Papers/arxiv_2204_06853.lean` | Re-exports all six paper modules |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2204_06853'
```
