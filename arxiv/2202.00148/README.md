# On the Degree of Approximation of Continuous Functions by a Linear Transformation of Their Fourier Series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xhevat Z. Krasniqi, *On the degree of approximation of continuous functions by a linear transformation of their Fourier series* (`arXiv:2202.00148v2`). All definitions, auxiliary lemmas, main theorems, and corollaries are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the degree of approximation of continuous functions by a linear transformation of their Fourier series*
- **Author(s)**: Xhevat Z. Krasniqi
- **Copyright**: Copyright © 2022 Xhevat Z. Krasniqi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00148 (`arXiv:2202.00148v2`); DOI: https://doi.org/10.46298/cm.9273; *Communications in Mathematics*, Volume 30 (2022), Issue 1 (May 12, 2022), pp. 37–53 (`cm:9273`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Carrier**: `2π`-periodic continuous real-valued functions are modeled on the canonical compact quotient `C(AddCircle (2 * Real.pi), ℝ)` equipped with the uniform sup-norm `‖·‖`, symmetric Fourier partial sums `AddCircle.circlePartialSum`, Dirichlet kernels `AddCircle.circleDirichletKernel`, and uniform modulus of continuity `AddCircle.supModulus`.
- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Coverage**: All mathematical statements in the source paper (`arXiv:2202.00148v2`) are formalized inside `namespace Papers.arxiv_2202_00148`:
  - Section 1 (`Defs.lean`, `VariationClasses.lean`, `MainResults.lean`): matrix transform `T_{n,A}(f)`, modulus of continuity `ω(δ, f)`, mediate-function conditions (3)–(4), Leindler's sequence classes `RBVS`/`HBVS`, Krasniqi's weighted row-variation conditions (8)–(9), the Section 1 Remark (`β = 0` and `(k + 1)^{-β} a_{n,k}` equivalences), Leindler's Theorem 5, and Chandra's Theorems 1–4.
  - Section 2 (`AuxiliaryLemmas.lean`): Lemma 6, Lemma 7, Lemma 8, and Lemma 9 (both kernel estimates).
  - Section 3 (`MainResults.lean`): Theorem 10, Theorem 11 (both the modulus-plus-mediate bound (14) and the mediate-only bound (15)), Theorem 12, and Theorem 13.
  - Section 4 (`Corollaries.lean`): Corollary 4.1 (Nörlund means `N_n(f)`), Corollary 4.2 (Riesz means `R_n(f)`), and Corollary 4.3 (Riesz means for `Lip(α)` functions with `0 < α ≤ 1`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2202_00148.lean`](Papers/arxiv_2202_00148/) | Top-level public export module for `Papers.arxiv_2202_00148` |
| [`Papers/arxiv_2202_00148/Defs.lean`](Papers/arxiv_2202_00148/Defs.lean) | `2π`-periodic carrier lift, Fourier partial sums `S_k(f)`, matrix means `T_{n,A}(f)`, symmetric differences `ψ_x(t)`, kernels `K_n(t)`, and integral representations |
| [`Papers/arxiv_2202_00148/VariationClasses.lean`](Papers/arxiv_2202_00148/VariationClasses.lean) | Modulus of continuity `ω(δ, f)`, `Lip(α)`, mediate functions, `RBVS`/`HBVS`, weighted row-variation classes, Nörlund/Riesz means, and `lipschitzMediateFun` |
| [`Papers/arxiv_2202_00148/AuxiliaryLemmas.lean`](Papers/arxiv_2202_00148/AuxiliaryLemmas.lean) | Section 2 auxiliary results (Lemmas 6–9) |
| [`Papers/arxiv_2202_00148/MainResults.lean`](Papers/arxiv_2202_00148/MainResults.lean) | Section 3 main approximation theorems (Theorems 10–13) and Section 1 specializations (Theorems 1–5) |
| [`Papers/arxiv_2202_00148/Corollaries.lean`](Papers/arxiv_2202_00148/Corollaries.lean) | Section 4 Nörlund, Riesz, and `Lip(α)` approximation corollaries (Corollaries 4.1–4.3) |

## Formalization Notes

- **Standing matrix conventions**: Following Section 1 of the paper, the lower-triangular structure (`IsLowerTriangular a`), entry nonnegativity (`IsNonnegMatrix a`), row normalization (`IsNormalizedMatrix a`), exponent condition `0 ≤ β`, and uniformity of the variation constant in `n` are stated explicitly as hypotheses in the Lean theorems.
- **Mediate-function domain and index guards**: In Theorems 1, 2, 4, 5, 10, 11, and 13 and Corollaries 4.1–4.2, the mediate-function hypotheses (3)–(4) are stated explicitly on `(0, π]` (with companion versions on `(0, 1]` where the split point `a_{n,n}` or `a_{n,0}` lies in `(0, 1]`). In Theorems 2 and 3, `1 ≤ n` is stated explicitly so that `π / n ∈ (0, π]`.
- **Riesz-mean positivity for `Lip(α)`**: In Corollary 4.3, positivity `0 < p_n / P_n` is established directly from the weighted row-variation and normalization hypotheses so that `log(π P_n / p_n)` is well-defined.
