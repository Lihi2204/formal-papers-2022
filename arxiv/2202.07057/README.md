# Bases Equivalent to the Unit Vector Basis of $c_0$ or $\ell_p$ (`arXiv:2202.07057v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
(`arXiv:2202.07057v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and typographical slips identified while formalizing
P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
(`arXiv:2202.07057v1`, compiled source `main.tex`, lines 1–328).

### 1. Missing Subsymmetry Hypothesis in Theorem 2.3 (`main.tex:195-205`)

- **Compiled statement (`main.tex:196`)**: Theorem 2.3 is stated for an arbitrary unconditional
  basis $\{x_n\}_{n=1}^{\infty}$ of a Banach space $X$, asserting equivalence between:
  1. $\{x_n\}_{n=1}^{\infty}$ being equivalent to the unit vector basis of $c_0$ or $\ell_p$
     ($1 \le p < \infty$);
  2. uniform $K$-equivalence of all finitely supported unit-vector block bases of
     $\{x_n\}_{n=1}^{\infty}$ and $\{x_n^*\}_{n=1}^{\infty}$;
  3. uniform $K$-complementation of all finitely supported unit-vector block bases of
     $\{x_n\}_{n=1}^{\infty}$ and $\{x_n^*\}_{n=1}^{\infty}$.
- **Note**: Without subsymmetry, both `(3) ==> (2)` and `(3) ==> (1)` are false—not only for
  non-seminormalized bases, but even for normalized $1$-unconditional bases:
  - On the separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{K})$
    ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), the scaled basis $b_n = 2^{-n} e_n$ is an
    unconditional Schauder basis whose finitely supported block basic sequences (both primal and
    dual) are all $1$-complemented via orthogonal projection, so `(3)` holds with $K = 1$; however,
    $\inf_n \|b_n\| = 0$, so $\{b_n\}_{n=1}^{\infty}$ is not equivalent to the unit vector basis of
    $c_0$ or $\ell^p$ ($1 \le p < \infty$).
  - On the $\ell^1$-sum of finite-dimensional Euclidean spaces
    $X = \bigl(\bigoplus_{k=0}^{\infty} \ell_2^{k+1}\bigr)_{\ell^1}$, the canonical unit vector basis
    is a normalized $1$-unconditional Schauder basis whose finitely supported unit-vector block bases
    (both primal and dual) are uniformly $3$-complemented (combining orthogonal projections on
    interior blocks with the at-most-$2$ straddling interval bound at block boundaries), so `(3)`
    holds with $K = 3$; however, averaging $L$ basis vectors from distinct summands and shifting
    into a single large $\ell_2^{M+1}$ summand violates uniform block equivalence (`(2)`) and hence
    classical equivalence (`(1)`).
  - Moreover, in the proof of `(3) ==> (2)` (`main.tex:225`, setting $v_1 = x_1$ as a unit vector)
    and `(2) ==> (1)` (`main.tex:246-267`, applying Lindenstrauss–Tzafriri Theorem 2.a.9,
    Proposition 3.a.6, and Theorem 3.a.10), the argument relies on subsymmetry of the basis.
- **Formalization**:
  - `Papers.arxiv_2202_07057.non_seminormalized_counterexample_three_imp_one` constructs the
    explicit counterexample $b_n = 2^{-n} e_n$ on $\ell^2(\mathbb{N}, \mathbb{K})$ satisfying
    `HasDualUniformFinBlockComplemented b` and `¬ IsEquivalentToClassicalUnitBasis b`.
  - `Papers.arxiv_2202_07057.normalized_counterexample_three_imp_two_and_one` (backed by
    `Papers/arxiv_2202_07057/NormalizedCounterexample.lean`) constructs the normalized
    $1$-unconditional counterexample `ell2SumBasis 𝕜` on `ell2SumSpace 𝕜`, proving
    `(ell2SumBasis 𝕜).IsNormalized`, `HasDualUniformFinBlockComplemented (ell2SumBasis 𝕜)`,
    `¬ HasDualUniformFinBlockEquiv (ell2SumBasis 𝕜)`, and
    `¬ IsEquivalentToClassicalUnitBasis (ell2SumBasis 𝕜)`.
  - Under the repaired hypothesis `b.IsSubsymmetric`, `Papers.arxiv_2202_07057.main_theorem` and
    `Papers.arxiv_2202_07057.main_theorem_iff` establish the full equivalence `(1) ↔ (2) ↔ (3)`.

### 2. Diagonal Projection Coefficients in Theorem 2.3 `(3) ==> (2)` (`main.tex:218-221`)

- **Compiled argument (`main.tex:218-221`)**: Given disjoint unit blocks $v_i, w_i$ and a bounded
  projection $Q$ onto $[u_i]$ ($u_i = v_i + w_i$), the proof writes
  $Q v_i = \sum_j b_{ij} u_j$ and $Q w_i = \sum_j c_{ij} u_j$ with $b_{ii} + c_{ii} = 1$, and
  defines $T : [Q v_i] \to [w_i]$ by $T(Q v_i) = w_i$ so that the diagonal $D$ of $T Q$ maps
  $v_i \mapsto w_i$. If $Q$ projects onto $[u_i]$ along $[w_i]$, then $Q v_i = u_i$ and
  $Q w_i = 0$ ($b_{ii} = 1$, $c_{ii} = 0$), so no bounded operator on $[u_i]$ maps $Q w_i \mapsto v_i$
  and $T Q$ has matrix entries proportional to $b_{ij}$ rather than $b_{ij} + c_{ij}$.
- **Formalization**:
  - `Papers.arxiv_2202_07057.rademacher_diagonal_domination` and
    `Papers.arxiv_2202_07057.disjointBlocks_equiv_of_diag_lower` formalize Casazza's Rademacher
    diagonal-averaging argument directly under explicit lower bounds $\|b_{ii}\|, \|c_{ii}\| \ge c > 0$.
  - `Papers.arxiv_2202_07057.thm_2_3_three_imp_two` repairs the unconditional proof of
    `(3) ==> (2)` by forming $p_i + t q_i$ with $t = (2 C_f K_c C_q + 1)^{-1} > 0$, which forces
    $\beta_i + t \gamma_i = 1$ and $|\gamma_i| \le C_f K_c C_q$, guaranteeing $|\beta_i| \ge 1/2 > 0$.

### 3. Minor Typographical Slips in `main.tex`

- `main.tex:165`: Definition 2.1 prints $b_{n-km}$ instead of $b_{n-(i-1)m}$ in the formula for
  $U_i^\alpha$; formalized with the intended block offset `i * m + r` (`finBlockBasis`).
- `main.tex:200`: prints `"the the same result"`.
- `main.tex:269`: numbers the final step `"Step 5"` immediately after `"Step 3"` (no `"Step 4"`
  appears in the source).
- `main.tex:284`: prints `"Lwt"` for `"Let"`.

## Source & Attribution

- **Title**: *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
- **Author(s)**: P. G. Casazza
- **Copyright**: Copyright © 2022 P. G. Casazza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07057 (`arXiv:2202.07057v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

All new mathematical definitions, remarks, examples, open problem statements, and theorems in Sections 1–2 of
`main.tex` (lines 1–328) are formalized in Lean 4 under standard Lean axioms; the three cited Section 1
background theorems from the literature (Theorems 1.3, 1.7, and 1.8) are omitted as background:

- **Reusable Functional-Analysis API (`PaperLib/Analysis/UnconditionalBasisRigidity/Subsymmetric.lean`)**:
  quantitative $K$-equivalence (`GeneralSchauderBasis.IsKEquivalent`, `UnconditionalSchauderBasis.IsKEquivalentToSeq`),
  subsymmetric unconditional bases (`UnconditionalSchauderBasis.IsSubsymmetric`), dual unconditional basic sequences
  (`UnconditionalSchauderBasis.dualBasis`), $K$-complemented subspaces (`Submodule.IsKComplemented`), block basic
  sequences (`UnconditionalSchauderBasis.IsBlockBasicSequence`), growth characterizations of $C_0(\mathbb{N}, \mathbb{K})$
  and $\ell^1(\mathbb{N}, \mathbb{K})$, and the quasi-multiplicative power-law dichotomy
  (`UnconditionalSchauderBasis.exists_rpow_bounds_of_quasiMultiplicative`).
- **Block Bases and Equivalence Criteria (`Papers/arxiv_2202_07057/`)**:
  - `Defs.lean`: infinitely supported (`infBlockBasis`, Definition 1.5) and finitely supported (`finBlockBasis`,
    Definition 2.1) block sequences generated by a single vector, uniform block equivalence and complementation
    predicates (`HasUniformFinBlockEquiv`, `HasDualUniformFinBlockEquiv`, `HasUniformFinBlockComplemented`,
    `HasDualUniformFinBlockComplemented`), classical target equivalence (`IsEquivalentToClassicalUnitBasis`), and
    Problem 2.5 (`OneSidedSubsymmetricBlockEquivSufficient`, `OneSidedDualBlockEquivSufficient`,
    `OneSidedBlockComplementedSufficient`, `OneSidedDualBlockComplementedSufficient`,
    `Problem25OneSidedSufficient`, alongside `OneSidedBlockEquivalenceSufficient`).
  - `GarlingBasis.lean`: Garling's space $g(w, 1)$ (`GarlingSpace 𝕜`, `garlingBasis 𝕜`,
    `garlingBasis_isSubsymmetric`) with weight $w_k = (k + 1)^{-1/2}$.
  - `SubsymmetricBlocks.lean`: Theorem 2.2 (`finBlockBasis_isEquivalent_of_isSubsymmetric`) and
    Remark 1.6 for `nSeq = id` (`infBlockBasis_isEquivalent_of_isSymmetric`,
    `infBlockBasis_permutation_bounds_of_isSymmetric`).
  - `Remark1_6.lean`: full positive and negative claims of Remark 1.6 (`isSubsymmetric_of_isSymmetric`,
    `summable_infBlockBasis_term_of_isSymmetric_subseq`,
    `infBlockBasis_subseq_isEquivalent_of_isSymmetric`,
    `infBlockBasis_subseq_permutation_bounds_of_isSymmetric`, and
    `remark_1_6_subsymmetric_counterexample` via `garlingBasis 𝕜`).
  - `ClassicalDirection.lean`: Theorem 2.3 `(1) ==> (2), (3)` (`thm_2_3_one_imp_two_and_three`) for bases
    equivalent to the unit vector basis of $C_0(\mathbb{N}, \mathbb{K})$ or $\ell^p(\mathbb{N}, \mathbb{K})$
    ($1 \le p < \infty$).
  - `ComplementationToEquivalence.lean`: Rademacher diagonal-projection bound (`rademacher_diagonal_domination`) and
    disjoint-block equivalence (`disjointBlocks_equiv_of_diag_lower`) from Theorem 2.3 `(3) ==> (2)`.
  - `EquivalenceToClassical.lean`: Theorem 2.3 `(2) ==> (1)` (`thm_2_3_two_imp_one`) via Steps 1–5
    (`step1_quasiMultiplicative`, `step1_lambda_dichotomy`, `lt_prop_3_a_6_subsymmetric`, `step2_dual_mu_bounds`,
    `step3_upper_lp_bound`, `step3_upper_lq_dual_bound`, `step5_lower_lp_bound`).
  - `NormalizedCounterexample.lean`: normalized $1$-unconditional counterexample `ell2SumBasis 𝕜` on
    `ell2SumSpace 𝕜 = (∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}` (`ell2SumBasis_isNormalized`,
    `ell2SumBasis_hasDualUniformFinBlockComplemented`, `ell2SumBasis_not_hasUniformFinBlockEquiv`,
    `ell2SumBasis_not_hasDualUniformFinBlockEquiv`, `ell2SumBasis_not_isEquivalentToClassicalUnitBasis`).
  - `MainTheorem.lean`: unconditional `(3) ==> (2)` (`thm_2_3_three_imp_two`), `(3) ==> (1)`
    (`thm_2_3_three_imp_one`), the full Theorem 2.3 equivalence `(1) ↔ (2) ↔ (3)` (`main_theorem`, `main_theorem_iff`)
    under `b.IsSubsymmetric`, and the counterexamples `non_seminormalized_counterexample_three_imp_one` and
    `normalized_counterexample_three_imp_two_and_one` showing that `(3) ==> (2)` and `(3) ==> (1)` fail
    without subsymmetry even for normalized unconditional bases (see `## Formalization Notes`).
  - `SummingBasis.lean`: Remark 2.4 and the unnumbered summing-basis example (`summingBasis`,
    `summingBasis_not_unconditional`, `summingBasis_subseq_isOneComplemented`).
