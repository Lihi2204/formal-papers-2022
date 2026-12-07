# The Variance of the Sum of Two Squares over Intervals in $\mathbb{F}_q[T]$: I (`arXiv:2204.04459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Yiasemides, *"The Variance of the Sum of Two Squares over Intervals
in $\mathbb{F}_q[T]$: I"* (`arXiv:2204.04459v1`), proved under standard Lean axioms.

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX statements in
`Sums_of_Squares_p1_v1.tex` (`arXiv:2204.04459v1`, submitted
2022-04-09) and mathematical truth under the paper's standing assumptions. Each entry cites the
exact source location, describes the discrepancy, points to a compiling Lean counterexample on
genuine carriers, and identifies the proved sharp statement.

---

### 1. Odd-Characteristic Hypothesis Required for Quadratic Multisets, Character Sums, and Variance

- **Source location (`arXiv:2204.04459v1`)**:
  - Section 1, Theorem 1 (lines 246–288);
  - Section 3.3, Lemma 3 (lines 935–965, proof lines 1012 and 1037) and Lemma 4 (lines 1050–1079);
  - Section 4, Lemma 1 (lines 1484–1509).
- **Note**: Section 1 defines $\mathcal{A} = \mathbb{F}_q[T]$ for any prime power $q$ without
  restricting to odd $q$, and Theorem 1, Section 3.3 Lemmas 3–4, and Section 4 Lemma 1 omit the
  hypothesis $\operatorname{char}(\mathbb{F}_q) \neq 2$. However, the proof of Section 3.3 Lemma 3
  (lines 1012 and 1037) divides by $2\lambda$ in the bijective change of variable
  $v_1 \mapsto (2\lambda)^{-1}(v_1 - \alpha'_l v_2)$, which fails when $2 = 0$ in $\mathbb{F}_q$. In
  characteristic $2$, off-diagonal symmetric terms $2\lambda v_1 v_2$ vanish identically, so the
  quadratic value multisets, character-sum vanishing for $\pi_s \geq 2$, and the variance formula in
  Theorem 1 all fail.
- **Compiling Lean counterexamples** (in `Papers/arxiv_2204_04459/CharTwoVariance.lean`):
  - `Papers.arxiv_2204_04459.lowerSkewTriangularHankel_multisets_char_two_counterexample`: over
    $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, the $2 \times 2$ non-strict lower skew-triangular Hankel
    matrix $M = H_{2,2}(0,1,0)$ has $\pi_s(M) = 2$, $\mathrm{MS}(M) \neq T_2$, and
    $\mathrm{MS}_{\mathcal{M}}(M) \neq F_2$.
  - `Papers.arxiv_2204_04459.alpha_contribution_char_two_counterexample`: for $\alpha = (0,1,0)$
    over $\mathrm{ZMod}\ 2$ and a nontrivial additive character $\psi$,
    $\pi_s(H_{2,2}(\alpha)) = 2$ yet $\sum_{e \in \mathbb{F}_2 \times \{1\}} \psi(e^T H_{2,2}(\alpha) e) = 2 \neq 0$.
  - `Papers.arxiv_2204_04459.intervalVariance_char_two_counterexample`: over $\mathrm{ZMod}\ 2$
    with $\gamma = 1$, $n = 1$, $m = 0$, and $h = 1$ (which lies in the range $n \leq h \leq 2n$
    where Theorem 1 predicts variance $0$),
    $\operatorname{Var}_{2, 1}(S_{1; 0}) = 1 \neq 0$.
- **Amended statements**:
  - Odd characteristic (`ringChar F ≠ 2`): `lowerSkewTriangularHankel_multisets`,
    `hankel_monicQuadMultiset_eq`, `sum_addChar_seqHankel_eq_zero_of_two_le_pi`,
    `sum_addChar_seqHankel_mul_neg_of_pi_le_one` (`FourierHankel.lean`), and
    `intervalVariance_main_theorem` (`VarianceMain.lean`).
  - Characteristic $2$ (`ringChar F = 2`): `intervalVariance_char_two` and
    `intervalVariance_pos_char_two_of_lt` (`CharTwoVariance.lean`) prove the exact formula
    $\operatorname{Var}_{2n, h}(S_{\gamma; m}) = q^{2m + h - 2n}(q^{n + \lfloor (h+1)/2 \rfloor} - q^h)$,
    which is strictly positive for every $0 \leq h < 2n$.

---

### 2. Sign discrepancies in Theorem 1 and Section 4 (Case 1, Subcases 1.2 and 1.3)

- **Source location (`arXiv:2204.04459v1`)**:
  - Section 1, Theorem 1 (lines 252, 253, and 263);
  - Section 4, Proof of Theorem 1, Case 1, Subcase 1.2 (line 1363) and Subcase 1.3 (line 1379).
- **Note**: In Subcase 1.2 ($m + 1 \leq n \leq 2m$, $2m - n \leq h \leq m - 1$), line 1362
  correctly obtains
  $$q^{2m+2h-1}\Big[q + q^{n-2m-h}(q^{m+1} - q^{h+1})\Big] = q^{2m+2h} + q^{n+m+h} - q^{n+2h},$$
  but line 1363 records a plus sign on the last term ($+q^{n+2h}$ instead of $-q^{n+2h}$). This
  carries into Theorem 1 (lines 252 and 263), which states
  $\frac{q^h}{q^n}(q^m + q^h)$ instead of $\frac{q^h}{q^n}(q^m - q^h)$.

  Similarly, in Subcase 1.3 ($m + 1 \leq n \leq 2m - 1$, $0 \leq h \leq 2m - n - 1$), line 1378
  correctly obtains
  $$q^{2m+2h-1}\Big[q + (2m - n - h)(q - 1)q^{-h} + q^{n-m-h+1} - q^{-h+1}\Big],$$
  which expands to
  $$q^{2m+2h} + (2m - n - h)(q - 1)q^{2m+h-1} + q^{n+m+h} - q^{2m+h},$$
  but line 1379 records $+q^{2m+h}$ instead of $-q^{2m+h}$. This carries into Theorem 1 (line
  253), which states
  $\frac{q^{m+h}}{q^{2n}}[q^n + q^m + (2m - n - h)(q - 1)q^{m-1}]$ instead of
  $\frac{q^{m+h}}{q^{2n}}[q^n - q^m + (2m - n - h)(q - 1)q^{m-1}]$.
- **Compiling Lean counterexamples** (in `Papers/arxiv_2204_04459/VarianceMain.lean`):
  - `Papers.arxiv_2204_04459.intervalVariance_case1_subcase2_sign_counterexample`: over
    $\mathrm{ZMod}\ 3$ with $\gamma = 1$, $n = 2$, $m = 1$, $h = 0$ (satisfying $n = 2m$ and
    $0 \leq h \leq m - 1$), the exact variance is $2/9$, whereas $\frac{q^h}{q^n}(q^m + q^h) = 4/9$.
  - `Papers.arxiv_2204_04459.intervalVariance_case1_subcase3_sign_counterexample`: over
    $\mathrm{ZMod}\ 3$ with $\gamma = 1$, $n = 3$, $m = 2$, $h = 0$ (satisfying
    $m + 1 \leq n \leq 2m - 1$ and $0 \leq h \leq 2m - n - 1$), the exact variance is $8/27$,
    whereas $\frac{q^{m+h}}{q^{2n}}[q^n + q^m + (2m - n - h)(q - 1)q^{m-1}] = 14/27$.
- **Amended statements**: `secondMoment_case1_subcase2`, `secondMoment_case1_subcase3`,
  `intervalVariance_case1_lt`, `intervalVariance_case1_eq`, and `intervalVariance_main_theorem`
  (`VarianceMain.lean`).

---

### 3. Reduced-Matrix Count Formula in Section 3.2, Lemma 2 When $p_1' = 0$

- **Source location (`arXiv:2204.04459v1`)**:
  - Section 3.2, Lemma 2 (lines 715–740).
- **Note**: For a $(\rho, \pi)$-partition $P = (p_1', p_1'', p_2, \ldots, p_t)$ with
  $r = p_1' + p_2 + \cdots + p_t$, Section 3.2, Lemma 2 states
  $|S_{\mathrm{Red}}(P)| = (q - 1)^t q^{r - t}$.
  The proof counts $t$ non-strict lower skew-triangular Hankel blocks $H_1', H_2, \ldots, H_t$,
  each contributing $(q - 1)q^{l - 1}$. This holds when $p_1' \geq 1$. When $p_1' = 0$, however,
  $H_1'$ is the $0 \times 0$ empty block and contributes only $1$ choice (not $(q - 1)q^{-1}$), so
  only the $t - 1$ blocks $H_2, \ldots, H_t$ contribute and the exact cardinality is
  $(q - 1)^{t - 1} q^{r - (t - 1)}$. (In Section 4, Lemma 2 sums over both $p_1' = 0$ and
  $p_1' = 1$, yielding the correct combined count
  $(q - 1)^{t - 1} q^{\rho_1 - (t - 1)} + (q - 1)^t q^{(\rho_1 + 1) - t} = (q - 1)^{t - 1} q^{\rho_1 - t + 2}$.)
- **Compiling Lean counterexample** (in `Papers/arxiv_2204_04459/HankelEnumeration.lean`):
  - `Papers.arxiv_2204_04459.reducedMatrices_piZero_formula_discrepancy`: over $\mathrm{ZMod}\ 3$,
    for $P_0 = (0, 2)$ ($t = 1, r = 0$), $|S_{\mathrm{Red}}(P_0)| = 1$ while
    $(q - 1)^1 q^{0 - 1} = 2/3$; for $P_1 = (0, 1, 1)$ ($t = 2, r = 1$),
    $|S_{\mathrm{Red}}(P_1)| = 2$ while $(q - 1)^2 q^{1 - 2} = 4/3$.
- **Formalized statement**: `card_reducedMatricesFinset`
  (`Papers/arxiv_2204_04459/HankelFiberEnum.lean`).

---

### 4. Degree Bound Remark for $S_T(B)$ at Even Degree

- **Source location (`arXiv:2204.04459v1`)**:
  - Section 1, line 206 (prose remark immediately following the definition of $S_T(B)$).
- **Note**: The remark asserts that if $B = E^2 + T F^2$ with $E, F \in \mathcal{M}$ and
  $\deg B = 2n$, then $\deg F < n - 1$. Because $2\deg E$ is even and $2\deg F + 1$ is odd, the
  leading terms cannot cancel, so $\deg B = \max(2\deg E, 2\deg F + 1) = 2n$ is equivalent to
  $\deg E = n$ and $\deg F \leq n - 1$ (i.e., $\deg F < n$). This remark is purely expository and is
  not used in any proof on $S_{\gamma; m}$.
- **Compiling Lean counterexample** (in `Papers/arxiv_2204_04459/Defs.lean`):
  - `Papers.arxiv_2204_04459.exists_monic_sq_add_X_mul_sq_natDegree_eq_sub_one`: over any field
    $F$, $E = X^2$ and $F_0 = X$ are monic with $(E^2 + X F_0^2).\mathrm{natDegree} = 4 = 2 \cdot 2$
    and $F_0.\mathrm{natDegree} = 1 = 2 - 1$ (so $\neg (F_0.\mathrm{natDegree} < 2 - 1)$).
- **Formalized statement**: `natDegree_of_eq_sq_add_X_mul_sq_even` (`Defs.lean`), proving
  $E.\mathrm{natDegree} = n$ and $F_0.\mathrm{natDegree} < n$.

## Source & Attribution

- **Title**: *The Variance of the Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I*
- **Author(s)**: Michael Yiasemides
- **Copyright**: Copyright © 2022 Michael Yiasemides (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04459 (`arXiv:2204.04459v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every formalizable definition, lemma, and main theorem in the compiled
source `Sums_of_Squares_p1_v1.tex` (`arXiv:2204.04459v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or `sorry`s, stated directly on canonical upstream types (`Polynomial`, `Matrix`, `AddChar`,
`Multiset`, `Matrix.hankelOfSeq`, `Matrix.IsHankelMatrix`, `Matrix.leadingPrincipalSubmatrix`,
`Matrix.IsUpperUnitriangular`, and `FiniteField.traceAddChar`):

- **Main result (`Theorem 1`)**: exact evaluation of the short-interval variance
  $\operatorname{Var}_{2n, h}(S_{\gamma; m})$ of the fixed-degree sum-of-two-squares function
  $S_{\gamma; m}(B) = |\{(E, F) \in \mathcal{M}_n \times \mathcal{M}_m : B = E^2 + \gamma F^2\}|$
  (modeled with explicit degree parameter `n` as `sumTwoSqFixed γ n m B`) for any finite field $F$
  of odd characteristic (`ringChar F ≠ 2`), $\gamma \in F^\times$, $0 \leq m < n$, and
  $0 \leq h \leq 2n$, across all four regimes ($m = 0$, $m + 1 \leq n \leq 2m - 1$, $n = 2m$, and
  $n \geq 2m + 1$), with the two sign discrepancies in Case 1 (Subcases 1.2 and 1.3) repaired and
  witnessed by counterexamples over `ZMod 3`.
- **Sections 3.1–3.3 Hankel reduction, enumeration, and quadratic value multisets**: the strict
  $(\rho, \pi)$-characteristic, reduced $(\rho, \pi)$-form (`hankelRed1` and `hankelRed`),
  $(\rho, \pi)$-partitions (`HankelPartition n`), finite-field reduced-matrix and Hankel-fiber
  enumeration (Section 3.2, Lemmas 2–3, with Lemma 2 repaired for $p_1' = 0$), and
  odd-characteristic quadratic value multisets (Section 3.3, Lemmas 2–4).
- **Section 4 Fourier–Hankel expansion, character sums, and pair counts**: the Fourier–Hankel
  second-moment identity, Section 4 Lemma 1 quadratic character-sum evaluations, and Section 4 Lemma 2
  simultaneous strict $(\rho, \pi)$-pair counts $N_{n, m, h}(\rho_2, \rho_1)$ across all seven
  subcases.
- **Characteristic $2$ companion analysis**: exact closed form for $S_{\gamma; m}(B)$, its
  short-interval sums, second moment, and variance when `ringChar F = 2`, together with compiling
  `ZMod 2` counterexamples showing that odd characteristic is necessary for Section 3.3, Section 4
  Lemma 1, and Theorem 1.

See `## Formalization Notes` for full details of the four source-statement discrepancies identified
during formalization, each paired with a compiling Lean counterexample and a proved repaired
statement.

## Section-to-Module Map

| Paper section (`arXiv:2204.04459v1`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (definitions, mean, variance, `S_T` remark) | `Papers/arxiv_2204_04459/Defs.lean` | `polyAbs`, `polysDeg`, `monicsDeg`, `polyInterval`, `bIndicator`, `sumTwoSqT`, `sumTwoSqConst`, `sumTwoSqFixed`, `intervalMean_eq`, `intervalVariance_eq_sub_sq`, `natDegree_of_eq_sq_add_X_mul_sq_even`, `exists_monic_sq_add_X_mul_sq_natDegree_eq_sub_one` |
| Section 1: Theorem 1 & Section 4: Cases 1.1–1.3, 2.1–2.4 | `Papers/arxiv_2204_04459/VarianceMain.lean` | `secondMoment_case1_subcase1`–`secondMoment_case2_subcase4`, `intervalVariance_case1_lt`, `intervalVariance_case1_eq`, `intervalVariance_case2`, `intervalVariance_case_m_zero`, `intervalVariance_main_theorem`, `intervalVariance_case1_subcase2_sign_counterexample`, `intervalVariance_case1_subcase3_sign_counterexample`, `intervalVariance_benchmarks_zmod_three` |
| Section 2: Motivation (Hankel sets, convolution, additive character orthogonality) | `Papers/arxiv_2204_04459/Defs.lean`, `Papers/arxiv_2204_04459/HankelBasic.lean`, `Papers/arxiv_2204_04459/HankelEnumeration.lean` | `exists_nontrivial_addChar`, `addChar_orthogonality`, `hankelSet`, `hankelZeroSkewSet`, `hankelZeroSkewRankSet`, `seqHankel`, `cornerSubmatrix`, `poly_mul_eq_dotProduct_hankel_X_pow`, `sum_coeff_mul_eq_dotProduct_seqHankel` |
| Section 3 & 3.1: Strict $(\rho, \pi)$-characteristic, reduced $(\rho, \pi)$-form, partitions | `Papers/arxiv_2204_04459/HankelBasic.lean`, `Papers/arxiv_2204_04459/HankelReduction.lean`, `Papers/arxiv_2204_04459/HankelPartitions.lean` | `strictHankelRho`, `strictHankelPi`, `IsLowerSkewTriangularHankel`, `hankelElim1`, `hankelRed1`, `hankelElim`, `hankelRed`, `hankelRed_leadingPrincipalSubmatrix`, `HankelPartition`, `HasHankelPartition`, `IsReducedHankel`, `hankelPartition` |
| Section 3.2: Reduced-matrix & Hankel-fiber enumeration (Lemmas 2–3) | `Papers/arxiv_2204_04459/HankelFiberEnum.lean`, `Papers/arxiv_2204_04459/HankelEnumeration.lean` | `reducedMatricesFinset`, `hankelFiberFinset`, `hankelPartitionFinset`, `card_reducedMatricesFinset`, `reducedMatrices_piZero_formula_discrepancy`, `card_hankelFiberFinset`, `card_hankelPartitionFinset` |
| Section 3.3: Quadratic value multisets (Lemmas 2–4) | `Papers/arxiv_2204_04459/QuadraticMultiset.lean` | `minkowskiSum`, `quadMultiset`, `monicQuadMultiset`, `unitLeadQuadMultiset`, `hankel_multisets_eq_hankelRed`, `lowerSkewTriangularHankel_multisets`, `hankel_monicQuadMultiset_eq` |
| Section 4: Fourier–Hankel identity & Lemma 1 ($\alpha$-contributions) | `Papers/arxiv_2204_04459/FourierHankel.lean` | `sumTwoSqFixed_eq_sum_addChar`, `secondMoment_eq_sum_hankel_addChar`, `sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi`, `sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one`, `sum_addChar_seqHankel_eq_zero_of_two_le_pi`, `sum_addChar_seqHankel_mul_neg_of_pi_le_one`, `secondMoment_eq_sum_hankelPairCount` |
| Section 4: Lemma 2 ($N_{n, m, h}(\rho_2, \rho_1)$ evaluation) | `Papers/arxiv_2204_04459/HankelPairCount.lean` | `hankelPairCount`, `hankelPairCount_eq`, `hankelPairCount_case1_subcase1`–`hankelPairCount_case2_subcase4` |
| Characteristic $2$ exact variance & odd-characteristic counterexamples | `Papers/arxiv_2204_04459/CharTwoVariance.lean` | `sumTwoSqFixed_char_two_of_odd_coeff_eq_zero`, `sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`, `sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_eq_zero`, `sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`, `secondMoment_char_two`, `intervalVariance_char_two`, `intervalVariance_pos_char_two_of_lt`, `lowerSkewTriangularHankel_multisets_char_two_counterexample`, `alpha_contribution_char_two_counterexample`, `intervalVariance_char_two_counterexample` |
| Export umbrella | `Papers/arxiv_2204_04459.lean` | Re-exports all 11 paper modules |
