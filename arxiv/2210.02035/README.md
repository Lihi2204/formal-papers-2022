# Formalization of *A Counterexample to a Directed KKL Inequality* (`arXiv:2210.02035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Quentin Dubroff, Shivam Nadimpalli, and Bhargav Narayanan
- **Source**: `directed-kkl-is-false.tex` (`arXiv:2210.02035v1`)
- **Umbrella module**: [`Papers/arxiv_2210_02035.lean`](Papers/arxiv_2210_02035/) (`Papers.arxiv_2210_02035`)
- **Paper modules**:
  - [`Papers/arxiv_2210_02035/Background.lean`](Papers/arxiv_2210_02035/Background.lean): 1-to-1 recalls of all Section 1 background inequalities
  - [`Papers/arxiv_2210_02035/Defs.lean`](Papers/arxiv_2210_02035/Defs.lean): conjecture predicates, bipartite hypercube splitting, and directed-tribes definitions
  - [`Papers/arxiv_2210_02035/Bipartite.lean`](Papers/arxiv_2210_02035/Bipartite.lean): directed Eldan–Gross reduction, Khot–Minzer–Safra bipartite distance sandwich, and directed-tribes bounds
  - [`Papers/arxiv_2210_02035/Counterexample.lean`](Papers/arxiv_2210_02035/Counterexample.lean): probabilistic second-moment existence proof, main counterexample theorem, conjecture refutations, and intended-domain non-vacuity witnesses
- **Supporting `PaperLib` modules**:
  - [`PaperLib/Analysis/BooleanFunction/DirectedIsoperimetry.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BooleanFunction/DirectedIsoperimetry.lean)
  - [`PaperLib/Analysis/BooleanFunction/SensitivityPillars.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BooleanFunction/SensitivityPillars.lean)

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *A Counterexample to a Directed KKL Inequality*
- **Author(s)**: Quentin Dubroff, Shivam Nadimpalli, Bhargav Narayanan
- **Copyright**: Copyright © 2022 Quentin Dubroff, Shivam Nadimpalli, Bhargav Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02035 (`arXiv:2210.02035v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Dubroff, Nadimpalli, and Narayanan refute the natural directed analogues of the Kahn–Kalai–Linial
(KKL) maximal-influence inequality and the Eldan–Gross sensitivity–influence inequality on the
Boolean hypercube $\{0, 1\}^n$. Viewing $\{0, 1\}^{2n} \simeq \{0, 1\}^n \times \{0, 1\}^n$, they
construct a random bipartite directed-tribes function

$$f(x, y) = \bigvee_{i = 1}^{n} \Bigl(\Bigl(\bigwedge_{j \in T_i} x_j\Bigr) \wedge (1 - y_i)\Bigr)$$

that is monotone in its first $n$ coordinates (so $\mathrm{Inf}^-_i(f) = 0$ for all $i < n$) and
anti-monotone in its last $n$ coordinates with bounded clause width (so $\mathrm{Inf}^-_i(f) = O(1/n)$
for all $i \ge n$), while maintaining constant distance $\varepsilon(f) = \Omega(1)$ to the cone of
monotone Boolean functions via the Khot–Minzer–Safra bipartite monotone–antimonotone variance
formula.

## Source-to-Lean Correspondence

All paper declarations live strictly inside `namespace Papers.arxiv_2210_02035` and are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Source item (`directed-kkl-is-false.tex`) | Lean declaration(s) in `Papers.arxiv_2210_02035` | Module |
|:--- |:--- |:--- |
| Section 1 (lines 98, 101, 139): average sensitivity, Poincaré & directed Poincaré inequalities | `totalInf_eq_expect_sensitivity`, `poincare_inequality`, `directed_poincare_inequality` | `Papers.arxiv_2210_02035.Background` |
| Theorem 1 (, lines 104–107): Talagrand's undirected $\sqrt{\mathrm{sens}}$ inequality | `talagrand_inequality` | `Papers.arxiv_2210_02035.Background` |
| Theorem 2 (, lines 111–114): $\{0, 1\}$-valued KKL maximal-influence theorem | `kkl_inequality` | `Papers.arxiv_2210_02035.Background` |
| Theorem 3 (, lines 118–121): Eldan–Gross sensitivity–influence inequality | `eldan_gross_inequality` | `Papers.arxiv_2210_02035.Background` |
| Theorem 4 (, lines 132–137): Khot–Minzer–Safra / Pallavoor–Raskhodnikova–Waingarten directed Talagrand inequality | `directed_talagrand_inequality` | `Papers.arxiv_2210_02035.Background` |
| Conjecture 1 (, lines 149–152) & directed Eldan–Gross remark (line 164) | `DirectedKKLConjecture`, `AsymptoticDirectedKKLConjecture`, `DirectedEldanGrossConjecture`, `AsymptoticDirectedEldanGrossConjecture`, `exists_negCoordInf_ge_of_directedEldanGrossConjecture` | `Papers.arxiv_2210_02035.Defs`, `Papers.arxiv_2210_02035.Bipartite` |
| Theorem 5 (, lines 156–163 & 182–188): bipartite directed-tribes counterexample & refutations | `exists_directed_kkl_counterexample`, `exists_directedTribesCube_counterexample`, `not_asymptoticDirectedKKLConjecture`, `not_directedKKLConjecture`, `not_asymptoticDirectedEldanGrossConjecture`, `not_directedEldanGrossConjecture` | `Papers.arxiv_2210_02035.Counterexample` |
| Lemma 7 (`Lemma 3.11 of [kms]`, lines 200–204): bipartite monotone–antimonotone distance sandwich | `kms_bipartite_monoDist_sandwich`, `kms_finTwoMul_monoDist_sandwich`, `monoDist_bipartiteCubeFun_eq`, `monoDist_finTwoMul_eq` | `Papers.arxiv_2210_02035.Bipartite` |

Remark 6 (lines 166–168) is a historical attribution note without mathematical content.
