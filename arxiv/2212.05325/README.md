# Description of the Class of Probability Measures on $\mathbb{Z}_2^3$ That Have a Trivial Equivalence Class

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Irina Il'inskaya's preprint *Description of the class of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence class* (`arXiv:2212.05325`).

Every compiled definition, lemma, theorem, corollary, and example from `main.tex` is formally verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All formalization declarations reside in `namespace Papers.arxiv_2212_05325`.

## Source & Attribution

- **Title**: *Description of the class of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence class*
- **Author(s)**: Irina Il'inskaya
- **Copyright**: Copyright © 2022 Irina Il'inskaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05325 (`arXiv:2212.05325v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

A probability measure $\mu \in M^1(X)$ on a locally compact abelian group $X$ has a *trivial equivalence class* ($\mu \in TEC(X)$) if every $\nu \in M^1(X)$ satisfying $|\widehat{\nu}(y)| = |\widehat{\mu}(y)|$ for all continuous characters $y$ is a shift $\mu_x$ or a centrally symmetric shift $(\mu_x)^-$. On $\mathbb{Z}_2^l$, every element has order dividing $2$, so central symmetry is the identity map.

The formalization covers:

1. **General setup and subgroup geometry (Sections 1–2)**:
   - Definitions 1–6 (`charFun`, `AreEquivalent`, `HasTrivialEquivalenceClass`, `generalizedPoisson`, `InU`, `InV`, `InW`).
   - Explicit classification of the order-$2$ subgroups $\mathfrak{A}_1 = \{H_1, \ldots, H_7\}$ and order-$4$ subgroups $\mathfrak{A}_2 = \{K_1, \ldots, K_7\}$ of $\mathbb{Z}_2^3$, Lemma 1 (items 1–4), and Figures 1–2.
2. **Main characterization theorem and corollary (Section 2)**:
   - **Theorem 4** (`theorem4`, `theorem4_general`): complete necessary and sufficient conditions for $\mu \in TEC(\mathbb{Z}_2^3)$ in terms of direct-sum decompositions $\mathbb{Z}_2^3 = X_1 \oplus X_2$ ($X_1 \in \mathfrak{A}_1$, $X_2 \in \mathfrak{A}_2$), conditions `I.1` and `I.2(a)–(c)` when $a_{\max} \le 1/4$, and conditions `II.1–II.4` when $a_{\max} > 1/4$.
   - **Corollary 1** (`corollary1`): if $a_{\max} > 5/6$, then $\mu \in TEC(\mathbb{Z}_2^3)$.
3. **Concrete examples and counterexamples (Section 3)**:
   - **Examples 1–7**: explicit parametric measure families illustrating `I.1 ∧ I.2(a)`, `I.1 ∧ I.2(b)` (failing `I.2(a)`), `I.1 ∧ I.2(c)`, `II.1` ($a_{\max} > 5/6$), `II.2`, `II.3`, and `II.4`.
   - **Examples 8–9**: explicit non-$TEC(\mathbb{Z}_2^3)$ measure families for $a_{\max} > 1/4$ and $a_{\max} \le 1/4$, together with the uniform Haar measure on $\mathbb{Z}_2^3$ at $\varepsilon = 1/8$.
4. **Prior results and Section 4 derivations from Theorem 4 (Sections 1 and 4)**:
   - **Theorem 1** (`theorem1`, `theorem1_l3_sufficiency_from_theorem4`): Carnal–Fel'dman criterion $\Pi_{\lambda m} \in TEC(\mathbb{Z}_2^l) \iff \lambda < \ln 3$ for all $l \ge 2$ and $\lambda > 0$, plus the direct derivation of sufficiency for $l = 3$ from Condition `II.1` of Theorem 4.
   - **Theorem 2** (`theorem2`, `theorem2_necessity`, `theorem2_sufficiency_from_theorem4`): criterion for 3-generator generalized Poisson measures on $\mathbb{Z}_2^3$, proving sufficiency via Condition `II.1` of Theorem 4.
   - **Theorem 3** (`theorem3`, `theorem3_boundary`, `theorem3_sufficiency_from_theorem4`): complete characterization of $TEC(\mathbb{Z}_2^2)$, boundary exclusion at $|S(\mu)| = 4, a_{\max} = 1/2$, and derivation of sufficiency across all six Section 4 cases from Theorem 4 via $\mathbb{Z}_2^2 \hookrightarrow \mathbb{Z}_2^3$.
5. **Walsh–Hadamard 128-system analysis (Section 5)**:
   - Complete decomposition of $|\widehat{\nu}(y)| = |\widehat{\mu}(y)|$ into the $2^7 = 128$ linear systems across families $\mathcal{A}, \mathcal{B}, \mathcal{C}_K, \mathcal{D}_K$, permutation equivariance $\sigma_1, \ldots, \sigma_7$, non-negativity and shift-triviality criteria, and the impossibility remark for simultaneous all-$\mathcal{C}_K$ triviality and all-$\mathcal{D}_K$ non-solvability.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2212_05325.lean`](Papers/arxiv_2212_05325/) | Top-level re-export umbrella for all 16 modules |
| [`Defs.lean`](Papers/arxiv_2212_05325/Defs.lean) | Characteristic functions, equivalence, $TEC(X)$, generalized Poisson, $\mathbb{Z}_2^3$ setup, Conditions `I.1`–`II.4` |
| [`WalshFourier.lean`](Papers/arxiv_2212_05325/WalshFourier.lean) | Characters on $\mathbb{Z}_2^l$, Walsh–Hadamard inversion, Poisson characteristic functions, and `cubeMeasure` API |
| [`Subgroups.lean`](Papers/arxiv_2212_05325/Subgroups.lean) | Explicit subgroups $H_1 \ldots H_7 \in \mathfrak{A}_1$ and $K_1 \ldots K_7 \in \mathfrak{A}_2$ |
| [`SubgroupGeometry.lean`](Papers/arxiv_2212_05325/SubgroupGeometry.lean) | Lemma 1 (items 1–4), Figures 1–2, and $W(H_1, K_1)$ characterization |
| [`SymmetryInvariance.lean`](Papers/arxiv_2212_05325/SymmetryInvariance.lean) | Translation and automorphism invariance on $\mathbb{Z}_2^l$ and $\mathbb{Z}_2^3$ |
| [`SignPatterns.lean`](Papers/arxiv_2212_05325/SignPatterns.lean) | Permutations $\sigma_1 \ldots \sigma_7$, solution transforms `coeffC`/`coeffD`, and 128 sign patterns |
| [`FourierFamilies.lean`](Papers/arxiv_2212_05325/FourierFamilies.lean) | Solution families $\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D}$ and non-negativity criteria |
| [`FourierSystems.lean`](Papers/arxiv_2212_05325/FourierSystems.lean) | Shift-triviality criteria, weight-to-measure construction, and system equivalence |
| [`ExamplesI.lean`](Papers/arxiv_2212_05325/ExamplesI.lean) | Examples 1–4 and $TEC(\mathbb{Z}_2^3)$ verifications (`example1Measure_zero_eq_haar`, `example{1,2,3,4}_hasTrivialEquivalenceClass`) |
| [`ExamplesII.lean`](Papers/arxiv_2212_05325/ExamplesII.lean) | Examples 5–9, $TEC(\mathbb{Z}_2^3)$ verifications (`example{5,6,7}_hasTrivialEquivalenceClass`), and counterexamples (`example9Measure_eq_haar`) |
| [`GeneralizedPoisson3Gen.lean`](Papers/arxiv_2212_05325/GeneralizedPoisson3Gen.lean) | Three-generator generalized Poisson measure `poisson3Gen`, Condition `II.1`, and Theorem 2 necessity |
| [`PriorTheorems.lean`](Papers/arxiv_2212_05325/PriorTheorems.lean) | Haar measure `haarZ2Pow`, Theorem 1 ($l \ge 2$), Theorem 3, and boundary case |
| [`MainTheoremNorm.lean`](Papers/arxiv_2212_05325/MainTheoremNorm.lean) | Automorphism normalizations and coordinate mass characterizations |
| [`MainTheoremCases.lean`](Papers/arxiv_2212_05325/MainTheoremCases.lean) | Proof of Theorem 4 for $a_{\max} \le 1/4$ and sufficiency for $a_{\max} > 1/4$ |
| [`MainTheorem.lean`](Papers/arxiv_2212_05325/MainTheorem.lean) | Necessity for $a_{\max} > 1/4$, `theorem4`, `theorem4_general`, and `corollary1` |
| [`Section4Derivations.lean`](Papers/arxiv_2212_05325/Section4Derivations.lean) | Derivations of Theorems 1 ($l = 3$), 2, and 3 from Theorem 4, and full `theorem2` |
| [Formalization Notes](#formalization-notes) | Formalization errata report (`None.`) |

## Formalization Notes

All definitions, Lemma 1, Theorems 1–4, Corollary 1, Examples 1–9, Section 4 derivations from Theorem 4, and Section 5 linear-system decompositions in `main.tex` (`arXiv:2212.05325`) were verified verbatim under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no mathematical discrepancies found.
