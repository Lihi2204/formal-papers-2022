# Multidimensional Threshold Matrices and Extremal Matrices of Order 2

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$* (`arXiv:2210.12405v3`, `math.CO`, 2022).

## Formalization Notes

Source: Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*, `arXiv:2210.12405v3` (`Extremal_matrices_of_order_2.tex`).

The five notes below record boundary and statement clarifications encountered while formalizing `arXiv:2210.12405v3`, together with verified counterexamples on the paper's carriers and the corresponding Lean 4 theorems.

### 1. Directional vs. Flat Hyperplane Rate Profile (Section 2, Theorem 6)

- **Source statement**: Section 2 defines the hyperplane profile $R(A)$ of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$ as the flat multiset of all $dn$ hyperplane rates $r_{i,j}$ ($i \in \{1, \dots, d\}$, $j \in \{1, \dots, n\}$), and Theorem 6 states that inequivalent threshold matrices have distinct profiles $R(A) \ne R(B)$. The proof of Theorem 6 permutes parallel hyperplanes within each direction and permutes directions, which preserves the nested multiset of $d$ per-direction rate multisets rather than reconstructing the grouping from the flat $dn$-element multiset.
- **Boundary counterexample (`counterexample_flatProfile_dim_two_order_four` in `HyperplaneProfile.lean`)**: At $d = 2, n = 4$, the two $4 \times 4$ threshold matrices with row/column rate multisets $\{\{3, 2, 2, 1\}, \{4, 3, 1, 0\}\}$ and $\{\{3, 3, 1, 1\}, \{4, 2, 2, 0\}\}$ have distinct directional profiles (hence are inequivalent under `IsMultiMatrixEquiv`), yet both have the same flat $8$-element rate multiset $\{4, 3, 3, 2, 2, 1, 1, 0\}$.
- **Formalized statements**: `directionalProfile_ne_of_isThresholdMultiMatrix_of_not_equiv` proves distinctness of the directional multiset-of-multisets profile `directionalProfile` for all $d, n$, and `flatProfile_ne_of_isThresholdMultiMatrix_order_two_of_not_equiv` proves distinctness of the flat profile `flatProfile` at order $n = 2$ for every dimension $d$.

### 2. Dimension $d = 1$ in the Threshold Class Upper Bound (Section 2.2, Theorem 8)

- **Source statement**: Theorem 8 states $T(d, n) \le n^{nd(d-1)} + 1$ without restricting $d$. In the proof, each hyperplane rate $r_{i,j}$ belongs to $\{0, 1, \dots, n^{d-1}\}$, which has $n^{d-1} + 1$ values rather than $n^{d-1}$.
- **Boundary counterexample (`counterexample_thresupbound_dim_one` in `ClassCount.lean`)**: At $d = 1, n = 2$, all four $1$-dimensional $(0,1)$-matrices of order $2$ are threshold and partition into $T(1, 2) = 3$ equivalence classes (of support sizes $0, 1, 2$), whereas $2^{2 \cdot 1 \cdot (1 - 1)} + 1 = 2$.
- **Formalized statements**: `thresholdMatrixClassCount_le` proves $T(d, n) \le n^{nd(d-1)} + 1$ for all $d \ge 2$ and all $n$ (tightening the per-direction count via unordered $n$-multisets from $\{0, \dots, n^{d-1}\}$), and `extremalMatrixClassCount_le` proves Corollary 9, $M(d, n) \le n^{nd(d-1)} + 1$, unconditionally for all $d, n \in \mathbb{N}$ (since $M(0, n) = 0$ and $M(1, n) \le 1$).

### 3. Small Dimensions in Hyperplane Rate Parity (Section 2.2, Proposition 10)

- **Source statement**: Proposition 10 states that in an extremal matrix of order $2$, all hyperplane rates have the same parity. The proof checks the base matrix with rates $r_{i,j} \in \{0, 2^{d-2}, 2^{d-1}\}$, which requires $2^{d-2}$ to be even (i.e., $d \ge 3$).
- **Boundary counterexample (`counterexample_rateparity_dim_two` in `ClassCount.lean`)**: At $d = 2$, the $2 \times 2$ extremal matrix `fun α : Fin 2 → Fin 2 ↦ α 0 == 0` has row-$0$ rate $2$ (even) and column-$0$ rate $1 = 2^{2-2}$ (odd).
- **Formalized statements**: `hyperplaneRate_mod_two_eq_of_isSelfDualBool` and `hyperplaneRate_mod_two_eq_of_isExtremalMultiMatrix_order_two` prove uniform hyperplane-rate parity for all $d \ge 3$.

### 4. Dimension $d = 3$ in the Order-$2$ Extremal Class Upper Bound (Section 2.2, Theorem 11)

- **Source statement**: Theorem 11 states that the number of inequivalent $d$-dimensional extremal matrices of order $2$ is at most $2^{d(d-3)}$.
- **Boundary counterexample (`counterexample_order_two_upper_bound_dim_three` in `ClassCount.lean`)**: At $d = 3$, the $3$-variable dictator and $3$-variable majority correspond to two inequivalent $3$-dimensional extremal matrices of order $2$, giving $M(3, 2) \ge 2 > 1 = 2^{3(3-3)}$.
- **Formalized statement**: `extremalMatrixClassCount_order_two_le` proves $M(d, 2) \le 2^{d(d-3)}$ for all $d \ge 4$.

### 5. Least Common Denominator Convention and Single-Layer Ratio in Diversity-$2$ Characterization (Section 3, Theorem 18)

- **Source statement**: Theorem 18 writes the two distinct positive essential weights as $x = p / q$ and $y = s / q$ ($p, s, q \in \mathbb{N}$, $0 < y < x < 1$) and concludes $\gcd(p, s) = 1$, $t_x p + t_y s = 2q - 1$, and $\delta(A) = 1 / q$, while deferring the normalization that $q$ is the least common denominator of $x$ and $y$ to the proof ("Let $q \in \mathbb{N}$ be the minimal number such that $x = p / q$, $y = s / q$").
- **Boundary counterexample (`counterexample_div2char_unreduced` in `SmallDiversity.lean`)**: At $(t_x, t_y, p, s, q) = (1, 3, 4, 2, 6)$ (representing $(x, y) = (2/3, 1/3)$ with non-minimal common denominator $q = 6$), `twoWeightCover` is the unique optimal hyperplane cover of an extremal order-$2$ matrix of diversity $2$, yet $\gcd(4, 2) = 2 \ne 1$, $t_x p + t_y s = 10 \ne 2q - 1$, and $\delta(A) = 1/3 \ne 1/6$.
- **Proof clarification**: In the forward ($\Rightarrow$) direction of the proof of Theorem 18, dividing the single-layer hyperplane-sum equations $\binom{t_x - 1}{r_x}\binom{t_y}{r_y} w = 1 - \delta$ and $\binom{t_x - 1}{r_x - 1}\binom{t_y}{r_y} w = 1$ yields the ratio $\frac{t_x - r_x}{r_x} = 1 - \delta$ (rather than the inverted $\frac{r_x}{t_x - r_x} = 1 - \delta$), which is identically satisfied when $\frac{r_x}{t_x} = \frac{1}{2 - \delta}$. The formalization in `SmallDiversity.lean` establishes the existence of a second tight layer directly without relying on that inverted ratio.
- **Formalized statements**: `div2char_rat` includes the minimal common denominator condition `Nat.Coprime (Nat.gcd p s) q` explicitly, and `div2char_real` states the equivalence for arbitrary real weights $0 < y < x < 1$ via existence of integers $p, s, q$ satisfying `IsDivTwoArith t_x t_y p s q`.

## Source & Attribution

- **Title**: *Multidimensional threshold matrices and extremal matrices of order $2$*
- **Author(s)**: Anna A. Taranenko
- **Copyright**: Copyright © 2022 Anna A. Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12405 (`arXiv:2210.12405v3`); arXiv `math.CO` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, corollary, and counterexample in `arXiv:2210.12405v3` is formalized inside `namespace Papers.arxiv_2210_12405` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems:

- **Carriers**: $d$-dimensional $(0,1)$-matrices of order $n$ are represented by `(Fin d → Fin n) → Bool`, linear-programming duality uses `PaperLib.Optimization.LinearProgramming.StrongDuality`, finite bipartite Hall marriage uses `Mathlib.Combinatorics.Hall.Finite`, base-$2$ logarithms use `Real.logb 2`, and Boolean threshold/self-dual functions and Zuev's 1989 asymptotic theorem are proved from first principles in `PaperLib.Combinatorics.BooleanFunction.{LinearThreshold, SignCubeArrangement, ZuevAsymptotics}`.
- **Conjectures formalized as `Prop` definitions**: the three conjectures recalled from Taranenko (*Discrete Math.* 344 (2021), Paper No. 112447) — `UniqueOptimalCoverConjecture` (Conjecture 3), `DeficiencyMultiplesConjecture` (Conjecture 4), and `UnitFractionDeficiencyConjecture` (Conjecture 5) — together with the new `AsymptoticExtremalThresholdConjecture` (Conjecture 14) posed in Section 2.2 are formalized as `Prop` definitions. None is assumed as a hypothesis: `UniqueOptimalCoverConjecture` and `DeficiencyMultiplesConjecture` are unconditionally refuted at $d = 9, n = 2$, the properties of the first three conjectures are proved unconditionally at order $2$ for diversity at most $2$, and the asymptotic coincidence of $\log_2 M(d, 2) / d^2$ and $\log_2 T(d, 2) / d^2$ is proved unconditionally at $n = 2$.
- **Boundary/statement refinements**: minor dimension and reduced-denominator boundary conditions identified during formalization are documented with concrete counterexamples in `## Formalization Notes`.

## Module Structure

### Paper modules (`Papers/arxiv_2210_12405/`)

- `Papers/arxiv_2210_12405.lean`: top-level re-export module for `Papers.arxiv_2210_12405`.
- `Papers/arxiv_2210_12405/ExtremalMatrix.lean`: Introduction and Section 1 — support, hyperplanes, equivalence `IsMultiMatrixEquiv`, polyplexes, polydiagonals, deficiency, extremal matrices `IsExtremalMultiMatrix`, hyperplane covers, rational LP strong duality, complementary slackness (Theorem 1), threshold matrices `IsThresholdMultiMatrix`, optimal-cover realization (Theorem 2), Conjectures 3–5, and the $2 \times 2$ witness.
- `Papers/arxiv_2210_12405/HyperplaneProfile.lean`: Section 2 opening and Section 2.1 — hyperplane rates `hyperplaneRate`, directional and flat profiles (Theorem 6 and $4 \times 4$ flat-profile counterexample), order-$2$ characterization via self-dual linear threshold Boolean functions (Theorem 7), and all $12$ Muroga–Tsuboi–Baugh $9$-variable examples refuting `UniqueOptimalCoverConjecture` and `DeficiencyMultiplesConjecture`.
- `Papers/arxiv_2210_12405/ClassCount.lean`: Section 2.2 and Introduction König–Hall–Egerváry remark — equivalence-class counts `thresholdMatrixClassCount` and `extremalMatrixClassCount`, general upper bounds (Theorem 8, Corollary 9), hyperplane rate parity (Proposition 10), improved order-$2$ upper bound (Theorem 11), Zuev asymptotics transfer (Theorems 12–13), `AsymptoticExtremalThresholdConjecture` (Conjecture 14), $2$-dimensional extremal rectangle characterization and count $\lfloor (n + 1) / 2 \rfloor$, and $2$-dimensional stepped matrices (Proposition 15) and staircase count $\binom{2n}{n}$.
- `Papers/arxiv_2210_12405/CoverDiversity.lean`: Section 1 zero-padding invariance and Section 3 foundations — essential-weight covers, zero-padding invariance, `HasDiversity`, two-block layer combinatorics, and the diversity-$1$ characterization (Proposition 17: `diversity_one_iff`, `cover_properties_of_hasDiversity_one`, `isExtremal_and_hasDiversity_one_iff`).
- `Papers/arxiv_2210_12405/SmallDiversity.lean`: Section 3 diversity-$2$ theorem (Theorem 18) and corollary — arithmetic characterization `div2char_rat` and arbitrary-real `div2char_real`, deficiency formula `deficiency_twoWeightCover_eq_inv_q`, optimal-cover uniqueness `hasUniqueOptimalCover_twoWeightCover`, corollary `cover_properties_of_hasDiversity_le_two` for diversity at most $2$, and concrete $4$-dimensional diversity-$2$ witness `witness_divTwo_one_three`.

### Shared library prerequisites (`PaperLib/Combinatorics/BooleanFunction/`)

- `PaperLib/Combinatorics/BooleanFunction/LinearThreshold.lean`: linear threshold and self-dual Boolean functions, Chow parameters and Chow's uniqueness theorem, hyperoctahedral symmetry, odd-variable majority, and threshold class counts.
- `PaperLib/Combinatorics/BooleanFunction/SignCubeArrangement.lean`: Zaslavsky hyperplane-region upper bound and Odlyzko's rank-$3$ non-singularity lemma for $\{ \pm 1 \}^n$ sign vectors.
- `PaperLib/Combinatorics/BooleanFunction/ZuevAsymptotics.lean`: Zuev's 1989 asymptotic theorem $\lim_{n \to \infty} n^{-2} \log_2 T(n) = 1$ for linear threshold and self-dual linear threshold Boolean functions.
