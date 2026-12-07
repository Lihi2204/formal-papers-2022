# Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture (`arXiv:2210.07062v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
zero `sorry`s of the mathematical definitions, theorems, field witnesses, and open-problem
predicates in K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner
Conjecture"* (`arXiv:2210.07062v1`).

## Source & Attribution

- **Title**: *Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2022 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07062 (`arXiv:2210.07062v1`); arXiv cs.IT (2022); staged
  LaTeX source in `WELCH.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2210_07062.lean` and
  `Papers/arxiv_2210_07062/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $\mathbb{K}$ be a non-Archimedean valued field satisfying the sum-of-squares ultrametric
identity
$$
  \left|\sum_{j=1}^n \lambda_j^2\right| = \max_{1 \le j \le n} |\lambda_j|^2
  \qquad (\forall \lambda_1, \dots, \lambda_n \in \mathbb{K},\ n \ge 1).
$$
Equipped with the bilinear inner product $\langle a, b \rangle = \sum_{j=1}^d a_j b_j$ on
$\mathbb{K}^d$, the paper establishes first- and higher-order non-Archimedean analogues of Welch's
classical frame bounds and formulates the non-Archimedean Zauner conjecture and equiangular line
problem.

All results proved in the paper are formalized unconditionally under standard Lean axioms:

- **Classical Welch bounds (Theorem 1.1)**: all four classical complex Welch bounds for unit
  vectors in $\mathbb{C}^d$ (`classical_welch_sum_bound`, `classical_welch_first_sum_bound`,
  `classical_welch_higher_order_bound`, `classical_welch_first_order_bound`), proved via the
  symmetric-monomial lift into $\mathrm{Sym}^m(\mathbb{C}^d)$ and `Projectivization.welch_first_bound`.
- **Sum-of-squares ultrametric property and field witnesses (Equation (2))**: algebraic
  consequences of `HasSumSqNormEqMax` (`|N| = 1`, `CharZero`, invertibility of `m!`, and
  non-Archimedean Cauchy–Schwarz), a complete nontrivially valued ultrametric witness on real
  formal Laurent series $\mathbb{R}(\!(X)\!)$ (`LaurentSeries ℝ`), and a proof that no $p$-adic
  field $\mathbb{Q}_p$ satisfies Equation (2).
- **First- and higher-order non-Archimedean Welch bounds (Theorems 2.1, 2.2, 2.3 & Remark 2.4)**:
  the symmetric tensor dimension formula $\dim(\mathrm{Sym}^m(\mathcal{V})) = \binom{d+m-1}{m}$,
  the normalized symmetric-power bilinear form satisfying
  $\langle u^{\otimes m}, v^{\otimes m} \rangle = \langle u, v \rangle^m$, and the first- and
  $m$-th order non-Archimedean Welch bounds both on $\mathbb{K}^d$ and on general $d$-dimensional
  bilinear spaces.
- **Section 3 open problems and conjectures**:
  - *Question 3.1*: formalized as `IsNonArchWelchEqualityPair` and proved for $1 \le n \le d$ and
    for $d = 1, n \ge 1$.
  - *Conjecture 3.2 (Non-Archimedean Zauner Conjecture)*: formalized as the open-conjecture
    predicates `NonArchimedeanZaunerConjectureFor` and `NonArchimedeanZaunerConjecture` (taking
    $n = d^2$ as in Question 3.1; under Equation (2), $|n| = |d^2| = 1$ for all $d, n \ge 1$ via
    `norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax`), shown to imply
    `IsNonArchWelchEqualityPair K d (d ^ 2)`, and proved unconditionally for $d = 1$ in general
    and for $d = 2$ over $\mathbb{R}(\!(X)\!)$.
  - *Definition 3.3, Theorem 3.4 & Question 3.5*: Gerzon's bound `gerzonBound` and all four classical
    lower bounds of Theorem 3.4—Bukh–Cox (`bukhCox_frame_bound`), Orthoplex/Rankin
    (`orthoplex_frame_bound`), Levenstein (`levenstein_frame_bound`), and Exponential
    (`exponential_frame_bound`), packaged in `classical_frame_bounds`—are proved unconditionally
    under standard Lean axioms. In the non-Archimedean setting, we prove via residue-field Gram
    matrices that unit vectors in $\mathbb{K}^d$ with $\|\langle \tau_j, \tau_k \rangle\| < 1$
    ($j \neq k$) satisfy $n \le d$, so $\max_{j \neq k} \|\langle \tau_j, \tau_k \rangle\| = 1$
    whenever $n > d \ge 1$, answering all four parts of Question 3.5 affirmatively
    (`offDiagMax_norm_ge_bukhCox_and_levenstein`, `offDiagMax_norm_ge_orthoplex_and_exponential`).
  - *Question 3.6 (Non-Archimedean Equiangular Line Problem)*: formalized as
    `IsNonArchEquiangular`, showing unboundedness at $a = 1, \gamma = 1$ and the sharp bound
    $n \le d$ when $a = 1$ and $\gamma < 1$.

## Formalization Notes

- **Explicit domain hypotheses on Theorem 3.4(iv) (Exponential bound)**: In `WELCH.tex`,
  Theorem 3.4(iv) states $\max_{1 \le j, k \le n,\ j \neq k} |\langle \tau_j, \tau_k \rangle| \ge 1 - 2n^{-1/(d-1)}$
  without explicitly writing $d \ge 2$ (and implicitly $n \ge 2$ so that off-diagonal pairs
  $j \neq k$ exist). In `exponential_frame_bound` and part (iv) of `classical_frame_bounds`, we
  add the explicit hypotheses `2 ≤ d` (so that the exponent denominator $d - 1$ is nonzero) and
  `2 ≤ n` (so that `offDiagMax` ranges over a nonempty set of off-diagonal pairs).
- **Free-variable typo repair in Conjecture 3.2(iii)**: In `WELCH.tex`, Conjecture 3.2(iii)
  writes $|\langle \tau_j, \tau_k \rangle|^2 = |n|$ for $1 \le j, k \le d^2$, $j \neq k$, where
  $n$ is a stray free variable carried over from Question 3.1 (which uses $n$ vectors, whereas
  Conjecture 3.2 specializes to $n = d^2$). In `NonArchimedeanZaunerConjectureFor`, we instantiate
  the right-hand side as `‖((d ^ 2 : ℕ) : K)‖` ($|d^2|$). Furthermore,
  `norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax` proves under `HasSumSqNormEqMax K` that
  `‖(n : K)‖ = ‖((d ^ 2 : ℕ) : K)‖ = 1` for all $d, n \ge 1$.

## Section-to-Module Mapping

| Source location (`WELCH.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (lines 106–123) | `ClassicalWelch.lean` | `offDiagMax`, `classical_welch_sum_bound`, `classical_welch_first_sum_bound`, `classical_welch_higher_order_bound`, `classical_welch_first_order_bound` |
| Section 2, Equation (2) (lines 83–85, 136–138) | `FieldWitnesses.lean` | `HasSumSqNormEqMax`, `norm_natCast_eq_one_of_hasSumSqNormEqMax`, `charZero_of_hasSumSqNormEqMax`, `norm_sum_sq_le_of_hasSumSqNormEqMax`, `hasSumSqNormEqMax_laurentSeries_real`, `exists_complete_nontriviallyNormedField_ultrametric_hasSumSqNormEqMax`, `not_hasSumSqNormEqMax_padic` |
| Section 2, Theorem 2.1 (lines 144–155) | `NonArchWelch.lean` | `stdNonArchInner`, `frameOperator`, `stdFrameOperator`, `first_order_nonArch_welch_bound`, `first_order_nonArch_welch_bound_unit` |
| Section 2, Theorem 2.2 (lines 177–182) | `NonArchWelch.lean` | `finrank_symPower`, `finrank_symPower_fin`, `symPowerBilinearForm`, `symPowerBilinearForm_tprod_const`, `symPowerBilinearForm_symm` |
| Section 2, Theorem 2.3 (lines 184–195), Abstract Equation (1), Remark 2.4 | `NonArchWelch.lean` | `nonArchWelchMax`, `higher_order_nonArch_welch_bound`, `higher_order_nonArch_welch_bound_unit`, `first_order_nonArch_welch_bound_hilbert`, `higher_order_nonArch_welch_bound_hilbert` |
| Section 3, Question 3.1 (lines 222–232) | `ZaunerAndEquiangular.lean` | `IsNonArchWelchEqualityPair`, `isNonArchWelchEqualityPair_of_le`, `isNonArchWelchEqualityPair_one` |
| Section 3, Conjecture 3.2 (lines 234–244) | `ZaunerAndEquiangular.lean` | `norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax`, `NonArchimedeanZaunerConjectureFor`, `NonArchimedeanZaunerConjecture`, `nonArchimedeanZaunerConjectureFor_imp_equalityPair`, `nonArchimedeanZaunerConjectureFor_one`, `nonArchimedeanZaunerConjectureFor_two_laurentSeries_real` |
| Section 3, Definition 3.3 (lines 246–255) | `ClassicalWelch.lean` | `gerzonBound`, `gerzonBound_real`, `gerzonBound_complex` |
| Section 3, Theorem 3.4 (lines 256–276) | `ClassicalWelch.lean`, `ClassicalFrameBounds.lean`, `ClassicalBukhCoxBound.lean`, `ClassicalExponentialBound.lean`, `ZaunerAndEquiangular.lean` | `bukhCoxLowerBound`, `levensteinLowerBound`, `exponentialLowerBound`, `bukhCox_frame_bound`, `orthoplex_frame_bound`, `weighted_second_welch`, `levenstein_frame_bound`, `exponential_frame_bound`, `classical_frame_bounds` |
| Section 3, Question 3.5 (lines 277–286) | `ZaunerAndEquiangular.lean` | `card_le_dim_of_norm_inner_lt_one`, `max_offDiag_norm_eq_one_of_gt_dim`, `offDiagMax_norm_eq_one_of_gt_dim`, `offDiagMax_norm_ge_of_le_one`, `offDiagMax_norm_ge_bukhCox_and_levenstein`, `offDiagMax_norm_ge_orthoplex_and_exponential` |
| Section 3, Question 3.6 (lines 288–295) | `ZaunerAndEquiangular.lean` | `IsNonArchEquiangular`, `exists_isNonArchEquiangular_one_one`, `card_le_dim_of_isNonArchEquiangular_one_lt_one` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2210_07062`
- `lake exe module-system Papers.arxiv_2210_07062`
