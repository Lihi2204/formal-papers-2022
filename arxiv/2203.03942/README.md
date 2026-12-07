# Formalization of *On the Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and open conjectures in Piotr Miska and Maciej Ulas, *On the Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$* (`arXiv:2203.03942v1`).

## Formalization Notes

The notes below record minor mathematical and typographic discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2203.03942v1`) during formalization, together with the corresponding Lean counterexamples and corrected statements.

### 1. Coefficient and Ordering in the Second Polynomial Family (Section 2, Remark 2.13)

- **Source location**: `main.tex`, lines 449–456 (`arXiv:2203.03942v1`).
- **Note**: Following the first polynomial family $(n_1(k), x_1(k), y_1(k), z_1(k))$ at lines 441–447 (where $t_1(k) = 4k^3 + 2k^2 + 2k - 2$), Remark 2.13 states a second family obtained via the parameter shift $k \mapsto k - 1$ (so $t_2(k) = 4k^3 - 10k^2 + 10k - 6 = t_1(k - 1)$):
  $$z = 2(4k^3 - 10k^2 + 10k - 6) + 32k^6 - 150k^5 + 352k^4 - 464k^3 + 392k^2 - 202k + 58.$$
  Expanding the shifted polynomial $2t_1(k-1) + 32(k-1)^6 + 32(k-1)^5 + 32(k-1)^4 - 16(k-1)^3 - 8(k-1)^2 - 10(k-1) + 8$ yields $-160k^5$ rather than $-150k^5$. In addition, the three non-unit entries $(y_1(k-1), z_1(k-1), x_1(k-1))$ are written in cyclic order rather than non-decreasing order $x \leq y \leq z$.
- **Lean verification and repair**:
  - `Papers.arxiv_2203_03942.family_two_paper_equation_ne` in [Papers/arxiv_2203_03942/Asymptotics.lean](Papers/arxiv_2203_03942/Asymptotics.lean) proves that with the printed `-150 k^5` coefficient, $\sigma_2(\overline{X}_n) \neq \sigma_n(\overline{X}_n)$ for every $k \geq 5$.
  - `Papers.arxiv_2203_03942.infinite_family_two_mem_solutionSetWith_three` in [Papers/arxiv_2203_03942/Asymptotics.lean](Papers/arxiv_2203_03942/Asymptotics.lean) proves that with the corrected `-160 k^5` coefficient and non-decreasing ordering, $(\overline{1}_{n-3}, x, y, z) \in S_3(n)$ for every $k \geq 5$.

### 2. Unit-Prefix Lengths in the Enumeration of $S(9)$ and $S(10)$ (Section 2, Theorem 2.14)

- **Source location**: `main.tex`, lines 474–475 (Theorem 2.14, `arXiv:2203.03942v1`).
- **Note**: In the explicit display of $S(9)$ (line 474), the fourth tuple is printed as $(\overline{1}_{67}, 3, 6, 29)$ (which has $70$ coordinates instead of $9$) rather than $(\overline{1}_{6}, 3, 6, 29)$. Similarly, in the display of $S(10)$ (line 475), the third tuple is printed as $(\overline{1}_{8}, 2, 13, 38)$ (which has $11$ coordinates instead of $10$) rather than $(\overline{1}_{7}, 2, 13, 38)$.
- **Lean verification and repair**:
  - `Papers.arxiv_2203_03942.solutionSet_nine_eq` and `Papers.arxiv_2203_03942.solutionSet_ten_eq` in [Papers/arxiv_2203_03942/Enumeration.lean](Papers/arxiv_2203_03942/Enumeration.lean) establish the exact sets $S(9)$ and $S(10)$ containing `tuple3 9 3 6 29` and `tuple3 10 2 13 38` respectively, matching the Table 1 cardinalities $|S(9)| = 5$ and $|S(10)| = 10$.

### 3. Candidate Set for $M(n) = 2$ in Conjecture 4.4 (Section 4)

- **Source location**: `main.tex`, lines 754–756 (`Conjecture 4.4`, `arXiv:2203.03942v1`).
- **Note**: Conjecture 4.4 states that the only $n \in \mathbb{N}_{\geq 3}$ with $M(n) = 2$ are $n = 3, 4, 5, 11, 41156$. Earlier in the same paragraph (`main.tex`, lines 747 and 751), the text itself records that $(k, n, x) = (3, 3, 3)$ yields $M(3) = 1$ (since $(3, 3, 3) \in S(3)$ has one distinct value) and $(k, n, x) = (4, 47, 7)$ yields $M(47) = 2$ (via $(\overline{1}_{43}, \overline{7}_4) \in S(47)$).
- **Lean verification and repair**:
  - `Papers.arxiv_2203_03942.minDistinctCount_three_eq_one` ($M(3) = 1$), `Papers.arxiv_2203_03942.minDistinctCount_fortyseven_eq_two` ($M(47) = 2$), and `Papers.arxiv_2203_03942.not_conjectureValuesM2_paper` in [Papers/arxiv_2203_03942/DistinctValues.lean](Papers/arxiv_2203_03942/DistinctValues.lean) prove that the literal candidate set $\{3, 4, 5, 11, 41156\}$ does not hold.
  - `Papers.arxiv_2203_03942.ConjectureValuesM2` in [Papers/arxiv_2203_03942/DistinctValues.lean](Papers/arxiv_2203_03942/DistinctValues.lean) formulates the repaired conjecture with candidate set $\{4, 5, 11, 47, 41156\}$.

## Source & Attribution

- **Title**: *On the Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$*
- **Author(s)**: Piotr Miska, Maciej Ulas
- **Copyright**: Copyright © 2022 Piotr Miska, Maciej Ulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03942 (`arXiv:2203.03942v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, splitting identity, upper and lower bound, divisor characterization, asymptotic third-last bound, explicit enumeration for $3 \leq n \leq 16$, $S_3(n)$ multiplicity and Pell-equation density theorem, minimal distinct-entry bound $M(n)$, and infinite extension theorem in Sections 1–4 of `arXiv:2203.03942v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- All declarations live inside `namespace Papers.arxiv_2203_03942` and are stated on canonical `Mathlib` and `TauCeti` types (`Fin n → ℕ`, `Multiset.esymm`, `Set.ncard`, `ArithmeticFunction.sigma 0`, `Pell.Solution₁`, `Filter.limsup`, `Filter.liminf`, and topological `closure` in `ℝ`).
- The three open problems formulated in Section 4 (Conjectures 4.4, 4.5, and 4.8) are formalized as explicit `Prop` predicates (`ConjectureValuesM2`, `ConjectureLimsupMEqFour`, `ConjectureSigmaThreeBounds`).
- Minor mathematical and typographic discrepancies in the preprint (a coefficient and ordering typo in Remark 2.13, two unit-prefix length misprints in Theorem 2.14, and the candidate list in Conjecture 4.4) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2203_03942.lean](Papers/arxiv_2203_03942/) | Overview | Top-level entry module re-exporting all six formalization leaves. |
| [Papers/arxiv_2203_03942/Defs.lean](Papers/arxiv_2203_03942/Defs.lean) | Sections 1–4 | `esymmTuple` ($\sigma_k(\overline{X}_n)$), `solutionSet` ($S(n)$), `solutionSetWith` ($S_i(n)$), splitting identities for $\sigma_1$ and $\sigma_2$ (equations (2) and (3)), disjoint union decomposition $S(n) = \bigsqcup_{i=0}^n S_i(n)$, `rhsFactor`, `rhsFactorThree`, `ratioSet` ($D$), `ratioSetThree` ($D_3$), `distinctCount`, and `minDistinctCount` ($M(n)$). |
| [Papers/arxiv_2203_03942/Boundedness.lean](Papers/arxiv_2203_03942/Boundedness.lean) | Section 2 | Prefix product bound $x_1 \cdots x_{n-2} \leq \binom{n}{2}$ (`Lemma 2.1`), emptiness $S_0(n) = S_1(n) = S_2(n) = \emptyset$ (`Lemma 2.2`), $i \leq 2 + \log_2 \binom{n}{2}$ (`Lemma 2.3`), leading ones for $n \geq 6$ and $n \geq 8$ (`Corollary 2.4`), divisor parametrization via $f(n, \overline{X}_{n-2})$ and finiteness of $S(n)$ (`Theorem 2.5`), intermediate bounds (`Lemma 2.8`, `Corollary 2.9`), sharp upper bounds $\sigma_2(\overline{X}_n) \leq n^2(3n-5)$ and $x_n \leq \frac{1}{2}n(3n-5)$ (`Theorem 2.7`), and extremal equality characterization (`Remark 2.10`). |
| [Papers/arxiv_2203_03942/Asymptotics.lean](Papers/arxiv_2203_03942/Asymptotics.lean) | Section 2 | Fractional-power inequality for $x_{n-2} \geq 1 + C(n-2)^{2/3}$ (`Lemma 2.11`), bound $x_{n-2} \leq 1 + \lfloor 2(n-2)^{2/3} \rfloor$ with equality only at $n = 3$ and finiteness above $C(n-2)^{2/3}$ for $C > 2^{-1/3}$ (`Corollary 2.12`), and the two explicit degree-18 polynomial families in $S_3(n)$ (`Remark 2.13`). |
| [Papers/arxiv_2203_03942/Enumeration.lean](Papers/arxiv_2203_03942/Enumeration.lean) | Section 2 | Certified finite search and exact set equalities for $S(n)$ and $|S(n)|$ (`Table 1`) for every $3 \leq n \leq 16$ (`Theorem 2.14`), nonemptiness $S(n) \neq \emptyset$ for all $n \geq 3$, and $\limsup_{n \to \infty} \max_{\overline{X}_n \in S(n)} x_n / x_{n-1} = +\infty$ (`Corollary 2.15`). |
| [Papers/arxiv_2203_03942/ThreeVariable.lean](Papers/arxiv_2203_03942/ThreeVariable.lean) | Section 3 | Divisor characterization of $S_3(n)$ (equation (13)) and upper bound on $|S_3(n)|$, lower bounds $|S_3(n)| \geq 3$ ($n = 3$ or $n \geq 5$) and $|S_3(n)| \geq \frac{1}{2}\tau(\frac{1}{2}(n-2)(3n-1))$ with $\limsup_{n \to \infty} |S_3(n)| = +\infty$ (`Theorem 3.2`), solvability criterion $4 \nmid n$ for $x = 3$ (`Remark 3.3`), Pell recurrence yielding infinitely many solutions with $x_{n-1} = x_n$ and $\liminf_{n \to \infty} \min_{\overline{X}_n \in S(n)} x_n / x_{n-1} = 1$ (`Theorem 3.4`), and density of $D_3$ and $D$ in $[1, +\infty)$ (`Theorem 3.5`). |
| [Papers/arxiv_2203_03942/DistinctValues.lean](Papers/arxiv_2203_03942/DistinctValues.lean) | Section 4 | Non-existence of constant solutions ($M(n) \neq 1$) for $n \geq 6$, equivalence between $M(n) = 2$ and integral points on $C_k : y^2 = P_k(x)$, exact values $M(3) = 1$ and $M(11) = M(47) = M(41156) = 2$, asymptotic bounds $\liminf_{n \to \infty} M(n) \leq 3$ and $\limsup_{n \to \infty} M(n) \leq 4$, extension of any $\overline{Y}_m \in \mathbb{N}_{\geq 2}^m \setminus \{(2,2),(2,3)\}$ to $(\overline{1}_k, \overline{Y}_m, Y) \in S(n)$ with $\limsup_{n \to \infty} \max_{\overline{X}_n \in S(n)} |X_n| = +\infty$ (`Theorem 4.6`), and the open conjectures of Section 4. |
