# Formalization of arXiv:2207.10331v1 — *On the Optimal Pairwise Group Testing Algorithm*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization of Ugnė Čižikovienė and Viktor Skorniakov, *On the Optimal Pairwise Group Testing
Algorithm* (`arXiv:2207.10331v1`) surfaced two mathematical statement discrepancies in
`main.tex`, each documented in Notes 1–2 below with compiling Lean counterexamples
and sharp amended theorems.

---

## Source & Attribution

- **Title**: *On the Optimal Pairwise Group Testing Algorithm*
- **Author(s)**: Ugnė Čižikovienė and Viktor Skorniakov
- **Copyright**: Copyright © 2022 Ugnė Čižikovienė and Viktor Skorniakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10331 (`arXiv:2207.10331v1`); DOI: https://doi.org/10.1214/24-BJPS603; Institute of Mathematical Statistics (`NOTICE`, dated 2022-07-21).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source**: `main.tex` (`arXiv:2207.10331v1`)
- **Root module**: `Papers/arxiv_2207_10331.lean` (`Papers.arxiv_2207_10331`)
- **Dependencies & namespace isolation**: Built over `Mathlib`, `TauCeti`, and concrete `PaperLib` modules (`PaperLib.Probability.GroupTesting.{Basic,Nested,LowerBound,Optimality}`, `PaperLib.Probability.LargeDeviations.GartnerEllis`, `PaperLib.Probability.CentralLimitTheorem.MgfConvergence`); every paper declaration lives inside `namespace Papers.arxiv_2207_10331` with zero cross-paper imports.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. (The informal conjectures discussed in Section 3, `main.tex:280–283`, are historical context rather than theorem statements or assumptions of the paper.)

## Highlights & Architectural Design

1. **Canonical group testing & decision-tree carriers (`PaperLib.Probability.GroupTesting.*`, `PairwiseTesting.lean`)**:
   - Models adaptive group testing protocols via `QueryComplexity.DTree (Finset α) Bool (Finset α)` queried against the perfect pooled-test oracle `ProbabilityTheory.groupOracle` (`BTA3`–`BTA4`), nestedness via `ProbabilityTheory.IsNestedAlgorithm`, and the Yao–Hwang Pairwise Testing Algorithm (PTA) via `ProbabilityTheory.IsPTA` and the canonical descending tree `Papers.arxiv_2207_10331.ptaPairTree`.
   - Models `BTA1`–`BTA2` on arbitrary probability spaces `(Ω, P)` via `ProbabilityTheory.iIndepFun` and `ProbabilityTheory.HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, ...⟩) P`, without imposing ambient `[Measurable (X i)]` hypotheses (`ptaNatCost` and `ptaCost` are proved unconditionally measurable with respect to `TauCeti.Probability.blockSigma`).
   - Proves Yao and Hwang's (1990) full nested-algorithm optimality theorem directly under standard Lean axioms in `PaperLib.Probability.GroupTesting.{LowerBound,Optimality}`, and uncovers endpoint ties at both $p = (2 - \sqrt{2})/2$ and $p = (3 - \sqrt{5})/2$ (Note 1).
2. **Finite matrix submonoid & explicit representation (`ExplicitFormula.lean`)**:
   - Formalizes the four-element $2 \times 2$ matrix submonoid $S = \{M_0, M_1, M_2, M_3\} \le M_2(\mathbb{R})$, right-absorption by $M_0$, the target set $A = \{M_1, M_0 M_1\}$, and the descending random matrix product $B_n B_{n-1} \cdots B_m$.
   - Proves Proposition 2.1 both deterministically for $\{0, 1\}$-valued indicators (`ptaCost_explicit_of_mem_zero_one`) and almost everywhere on arbitrary BTA probability spaces (`ptaCost_explicit_ae`), alongside deterministic and measure-theoretic disproofs of the $\bar{X}_{j-1}$ vs $\bar{X}_j$ typo in Equation (2.2) (Note 2).
3. **Closed-form MGF, exact moments, and limit laws (`MomentGenerating.lean`, `Asymptotics.lean`)**:
   - Proves strict positivity of the characteristic discriminant and root gap on $[0, 1]$ (guarding division in $\kappa_n(\lambda)$), strict root dominance $|\alpha_1(\lambda)| < \alpha_0(\lambda)$ on $(0, 1)$, Proposition 2.2 (`mgf_ptaCost_eq` for $n \ge 3$), and Corollary 2.1 (`integral_ptaCost_eq` and `variance_ptaCost_eq` for all $n \in \mathbb{N}$).
   - Proves the one-dimensional Gärtner–Ellis theorem directly under standard Lean axioms in `PaperLib.Probability.LargeDeviations.GartnerEllis` and combines it with Curtiss's MGF continuity theorem (`PaperLib.Probability.CentralLimitTheorem.MgfConvergence`) and Borel–Cantelli tail summability to establish all clauses of Corollary 2.2 ($L^2$-LLN, a.s.-LLN, Gaussian CLT, good rate function, and full LDP).
   - Includes `Papers.arxiv_2207_10331.pta_intended_domain_joint_witness_one_third` on the genuine infinite Bernoulli product space `Measure.infinitePi` at $p = 1/3 \in ((2 - \sqrt{2})/2, (3 - \sqrt{5})/2)$, verifying that all hypotheses and conclusions of Theorem 2.1, Propositions 2.1–2.2, and Corollaries 2.1–2.2 hold simultaneously.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, BTA1–BTA4, Nested GT & PTA definition (lines 178–198) | `PaperLib/Probability/GroupTesting/{Basic,Nested}.lean`, `PairwiseTesting.lean` | `ProbabilityTheory.groupOracle`, `ProbabilityTheory.ResolvesOn`, `ProbabilityTheory.IsNestedAlgorithm`, `ProbabilityTheory.IsPTA`, `Papers.arxiv_2207_10331.ptaPairTree`, `Papers.arxiv_2207_10331.ptaPairTree_isPTA`, `Papers.arxiv_2207_10331.ptaNatCost`, `Papers.arxiv_2207_10331.ptaCost` |
| Sec. 2, Theorem 2.1 (Yao and Hwang 1990, Theorem 1; lines 200–202) | `PaperLib/Probability/GroupTesting/{LowerBound,Optimality}.lean`, `PairwiseTesting.lean` | `Papers.arxiv_2207_10331.ptaPairTree_optimal_iff_mem_Icc`, `Papers.arxiv_2207_10331.ptaPairTree_unique_optimal_iff_mem_Ioo`, `Papers.arxiv_2207_10331.integral_ptaCost_le_of_isNestedAlgorithm`, `Papers.arxiv_2207_10331.isPTA_of_integral_cost_eq_ptaCost`, `Papers.arxiv_2207_10331.theorem1_closed_interval_uniqueness_false` |
| Sec. 2 & App. A, Proposition 2.1, Eqs. (2.1), (2.2), (A.1), (A.2), (A.3) (lines 205–227, 287–356) | `PairwiseTesting.lean`, `ExplicitFormula.lean` | `Papers.arxiv_2207_10331.ptaCost_two_ae`, `Papers.arxiv_2207_10331.ptaCost_three_ae`, `Papers.arxiv_2207_10331.ptaCost_succ_succ_ae`, `Papers.arxiv_2207_10331.ptaMatrix0`–`ptaMatrix3`, `Papers.arxiv_2207_10331.ptaMatrixSubmonoid`, `Papers.arxiv_2207_10331.ptaTargetMatrices`, `Papers.arxiv_2207_10331.ptaStepMatrix`, `Papers.arxiv_2207_10331.ptaDescMatrixProd`, `Papers.arxiv_2207_10331.ptaCost_explicit_of_mem_zero_one`, `Papers.arxiv_2207_10331.ptaCost_explicit_ae`, `Papers.arxiv_2207_10331.ptaCost_two_three_explicit_ae`, `Papers.arxiv_2207_10331.proposition2_1_literal_formula_false`, `Papers.arxiv_2207_10331.not_ae_ptaCost_four_eq_literal` |
| Sec. 2 & App. A, Proposition 2.2, Eqs. (2.3), (2.4), (2.5) (lines 230–244, 358–472) | `MomentGenerating.lean` | `Papers.arxiv_2207_10331.ptaDiscriminant`, `Papers.arxiv_2207_10331.ptaAlpha0`, `Papers.arxiv_2207_10331.ptaAlpha1`, `Papers.arxiv_2207_10331.ptaAlpha`, `Papers.arxiv_2207_10331.ptaKappa`, `Papers.arxiv_2207_10331.ptaKappa_succ_succ`, `Papers.arxiv_2207_10331.mgf_ptaCost_succ_succ`, `Papers.arxiv_2207_10331.mgf_ptaCost_eq` |
| Sec. 2 & App. A, Corollary 2.1, Eq. (2.6) (lines 246–253, 474–512) | `MomentGenerating.lean` | `Papers.arxiv_2207_10331.integral_ptaCost_eq`, `Papers.arxiv_2207_10331.variance_ptaCost_eq` |
| Sec. 2 & App. A, Corollary 2.2, Eq. (A.20) (lines 255–268, 514–645) | `PaperLib/Probability/LargeDeviations/GartnerEllis.lean`, `Asymptotics.lean` | `Papers.arxiv_2207_10331.ptaAsymptoticMean`, `Papers.arxiv_2207_10331.ptaAsymptoticVar`, `Papers.arxiv_2207_10331.ptaLogAlpha0`, `Papers.arxiv_2207_10331.ptaRateFunction`, `Papers.arxiv_2207_10331.isGoodRateFunction_ptaRateFunction`, `Papers.arxiv_2207_10331.ptaRateFunction_eq_zero_iff`, `Papers.arxiv_2207_10331.tendsto_integral_sq_ptaCost_div`, `Papers.arxiv_2207_10331.tendsto_eLpNorm_ptaCost_div`, `Papers.arxiv_2207_10331.summable_probReal_abs_ptaCost_div_sub_gt`, `Papers.arxiv_2207_10331.ae_tendsto_ptaCost_div`, `Papers.arxiv_2207_10331.tendsto_mgf_ptaCost_standardized`, `Papers.arxiv_2207_10331.tendstoInDistribution_ptaCost_clt`, `Papers.arxiv_2207_10331.tendsto_scaled_cgf_ptaCost`, `Papers.arxiv_2207_10331.hasLDP_ptaCost_div`, `Papers.arxiv_2207_10331.ptaCost_div_ldp_closed_upper`, `Papers.arxiv_2207_10331.ptaCost_div_ldp_open_lower`, `Papers.arxiv_2207_10331.ptaCost_asymptotic_results`, `Papers.arxiv_2207_10331.pta_intended_domain_joint_witness_one_third` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2207_10331/PairwiseTesting.lean` | 949 |
| `Papers/arxiv_2207_10331/ExplicitFormula.lean` | 865 |
| `Papers/arxiv_2207_10331/MomentGenerating.lean` | 796 |
| `Papers/arxiv_2207_10331/Asymptotics.lean` | 1,223 |
| `Papers/arxiv_2207_10331.lean` (root module) | 127 |
| **Paper Total** | **3,960** |

*(Supporting `PaperLib` modules authored under standard Lean axioms for this development: `PaperLib/Probability/GroupTesting/{Basic,Nested,LowerBound,Optimality}.lean` and `PaperLib/Probability/LargeDeviations/GartnerEllis.lean`.)*

## Formalization note 1 — Endpoint Non-Uniqueness in Theorem 2.1

1. **Source location**: `main.tex` (`arXiv:2207.10331v1`), Section 2 (Results),
   Theorem 2.1 (Yao and Hwang 1990, Theorem 1),
   lines 200–202 (also echoed in the Abstract, line 160, and Introduction, line 186):
   > *"The pairwise testing algorithm is the unique (up to the substitution of equivalent items)
   > optimal nested algorithm for all $n$ if and only if
   > $\frac{2-\sqrt{2}}{2}\le p\le \frac{3-\sqrt{5}}{2}$."*

2. **Counterexamples**:
   Expected-cost optimality of the Pairwise Testing Algorithm (PTA) over all nested group testing
   algorithms holds on the closed interval
   $\left[\frac{2-\sqrt{2}}{2}, \frac{3-\sqrt{5}}{2}\right]$, whereas *uniqueness* (up to item
   relabeling) fails at both endpoints:
   - **Left endpoint** $p = \frac{2-\sqrt{2}}{2}$ ($q = 1 - p = \frac{\sqrt{2}}{2}$, $2q^2 = 1$):
     on $n = 3$ items, the nested algorithm `tripleFin3` / `tripleIcc123` that tests the 3-item pool
     $\{1, 2, 3\}$ at the root is not a PTA tree (root pool size $3 \neq 2$), yet has expected cost
     $5 - 2q - q^2 - q^3 = \frac{9}{2} - \frac{5\sqrt{2}}{4} = 5 - 3q - q^2 + q^3$, tying PTA.
   - **Right endpoint** $p = \frac{3-\sqrt{5}}{2}$ ($q = 1 - p = \frac{\sqrt{5}-1}{2}$,
     $q^2 + q - 1 = 0$): on $n = 2$ items, individual one-by-one testing `indivTree` is a nested
     non-PTA algorithm (root pool size $1 \neq 2$) with expected cost $2 = 3 - q - q^2$, tying PTA.

3. **Compiling Lean disproofs**:
   - `Papers.arxiv_2207_10331.theorem1_closed_interval_uniqueness_false`
     (`Papers/arxiv_2207_10331/PairwiseTesting.lean`)
   - `ProbabilityTheory.tripleFin3_eq_pta_at_left_endpoint` and
     `ProbabilityTheory.indivTree_fin_two_eq_pta_at_right_endpoint`
     (`PaperLib/Probability/GroupTesting/Optimality.lean`)

4. **Sharp amended theorems**:
   - Closed-interval optimality iff $p \in \left[\frac{2-\sqrt{2}}{2}, \frac{3-\sqrt{5}}{2}\right]$:
     `Papers.arxiv_2207_10331.ptaPairTree_optimal_iff_mem_Icc`,
     `Papers.arxiv_2207_10331.integral_ptaCost_le_of_isNestedAlgorithm`
     (`Papers/arxiv_2207_10331/PairwiseTesting.lean`), and
     `ProbabilityTheory.pta_optimal_iff_mem_Icc`
     (`PaperLib/Probability/GroupTesting/Optimality.lean`).
   - Open-interval strict unique optimality iff
     $p \in \left(\frac{2-\sqrt{2}}{2}, \frac{3-\sqrt{5}}{2}\right)$:
     `Papers.arxiv_2207_10331.ptaPairTree_unique_optimal_iff_mem_Ioo`,
     `Papers.arxiv_2207_10331.isPTA_of_integral_cost_eq_ptaCost`
     (`Papers/arxiv_2207_10331/PairwiseTesting.lean`), and
     `ProbabilityTheory.pta_unique_optimal_iff_mem_Ioo`
     (`PaperLib/Probability/GroupTesting/Optimality.lean`).

---

## Formalization note 2 — Subscript Typo `\bar{X}_{j-1}` vs `\bar{X}_j` in Proposition 2.1

1. **Source location**: `main.tex` (`arXiv:2207.10331v1`), Section 2,
   Proposition 2.1, Equation (2.2), line 224:
   $$\sum_{j=3}^{n-1}(\bar{X}_{j-1}X_{j-2}+X_{j-1}+1)\left(X_j+\bar{X}_{j-1}\mathds{1}\{B_n B_{n-1}\cdots B_{j+1}\in A\}\right).$$

2. **Counterexample**:
   In the Appendix proof (`main.tex`, line 343), the sum over $j \in J_0 = \{j \mid X_j = 0\}$
   carries the factor $\bar{X}_j = 1 - X_j$, which was transcribed as $\bar{X}_{j-1}$ inside
   $\left(X_j + \bar{X}_{j-1}\mathds{1}\{B_n \cdots B_{j+1} \in A\}\right)$ on line 224.
   At $n = 4$ and $(X_1, X_2, X_3, X_4) = (0, 0, 1, 0)$:
   - PTA tests $\{3, 4\}$ (positive), $\{4\}$ (negative, so item $3$ is defective), and $\{1, 2\}$
     (negative), giving $T_4 = 3$ tests.
   - Here $B_4 = M_1 \in A$ and $B_4 B_3 = M_1 M_0 = M_0 \notin A$. The repaired $j = 3$ term (with
     $\bar{X}_j = \bar{X}_3 = 0$) gives $1 \cdot (1 + 0 \cdot 1) = 1$ and total $2 + 1 + 0 = 3 = T_4$,
     whereas the literal displayed $j = 3$ term (with $\bar{X}_{j-1} = \bar{X}_2 = 1$) gives
     $1 \cdot (1 + 1 \cdot 1) = 2$ and total $2 + 2 + 0 = 4 \neq 3$.
   - Under the Binomial Testing Assumptions ($p \in (0, 1)$, independent $X_i \sim \mathrm{Be}(p)$),
     the event $(X_1, X_2, X_3, X_4) = (0, 0, 1, 0)$ has strictly positive probability
     $p(1 - p)^3 > 0$, refuting almost-sure equality on every BTA probability space.

3. **Compiling Lean disproofs**:
   - Deterministic binary counterexample:
     `Papers.arxiv_2207_10331.proposition2_1_literal_formula_false`
     (`Papers/arxiv_2207_10331/ExplicitFormula.lean`)
   - Measure-theoretic BTA almost-everywhere refutation for all $p \in (0, 1)$:
     `Papers.arxiv_2207_10331.not_ae_ptaCost_four_eq_literal`
     (`Papers/arxiv_2207_10331/ExplicitFormula.lean`)
   - Canonical Bernoulli product-space instantiation:
     `Papers.arxiv_2207_10331.proposition2_1_bta_literal_formula_false`
     (`Papers/arxiv_2207_10331/ExplicitFormula.lean`)

4. **Sharp amended theorems**:
   - Deterministic explicit representation (`4 ≤ n`):
     `Papers.arxiv_2207_10331.ptaCost_explicit_of_mem_zero_one`
     (`Papers/arxiv_2207_10331/ExplicitFormula.lean`)
   - Measure-theoretic BTA almost-everywhere explicit representations:
     `Papers.arxiv_2207_10331.ptaCost_explicit_ae`,
     `Papers.arxiv_2207_10331.ptaCost_two_three_explicit_ae`, and
     `Papers.arxiv_2207_10331.ptaCost_explicit_bernoulliPi_ae`
     (`Papers/arxiv_2207_10331/ExplicitFormula.lean`).
