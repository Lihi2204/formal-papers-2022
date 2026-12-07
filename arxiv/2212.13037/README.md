# Equivalence and Automorphism Groups of Two Families of Maximum Scattered Linear Sets (`arXiv:2212.13037v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Tang and Yue Zhou, *"Equivalence and automorphism groups of two families of maximum scattered linear sets"*, proved completely `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

## Formalization Notes

The notes below record statement discrepancies and minor typographic slips observed while formalizing the compiled LaTeX source (`main.tex`, `arXiv:2212.13037v1`), together with the amended Lean statements and finite-field counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2212_13037/ErrataWitnesses.lean).

1. **Section 2, Lemma 2.5 (`main.tex`, lines 207–216)**:
   - **Note**: The lemma states $\sum_{x \in \mathbb{F}_{q^n}^*} x^d = -1$ if $q - 1 \mid d$ and $0$ otherwise. The correct divisibility condition over $\mathbb{F}_{q^n}^*$ is $q^n - 1 \mid d$ (using the multiplicative group order $\lvert \mathbb{F}_{q^n}^* \rvert = q^n - 1$).
   - **Counterexamples**: For $q = 2, n = 2, d = 1$ we have $q - 1 = 1 \mid 1$ while $\sum_{x \in \mathbb{F}_4^*} x = 0 \ne -1$ (`Papers.arxiv_2212_13037.lem2_counterexample`), and in odd characteristic for $q = 3, n = 2, d = 2$ we have $q - 1 = 2 \mid 2$ while $\sum_{x \in \mathbb{F}_9^*} x^2 = 0 \ne -1$ (`Papers.arxiv_2212_13037.lem2_counterexample_odd`).
   - **Amended Statements**: Proved for `ℕ` and `ℤ` exponents using `Nat.card E - 1 ∣ d` in `sum_units_pow_eq` and `sum_units_zpow_eq` ([`PowerSumCriteria.lean`](Papers/arxiv_2212_13037/PowerSumCriteria.lean)).

2. **Section 3, Lemma 3.3 and Theorem 3.5 (`main.tex`, lines 289–365 and 392–660)**:
   - **Note**: Both statements are formulated over the full semilinear groups $\Gamma\mathrm{L}(2, q^6)$ (Lemma 3.3) and $\mathrm{P\Gamma L}(2, q^6)$ with $\tau \in \mathrm{Aut}(\mathbb{F}_{q^6})$ (Theorem 3.5), whereas their proofs restrict $\tau$ to the relative Galois group $\mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$ (`main.tex` lines 295, 420) and split on $q \bmod 5$. When $q = p^{2k}$ with prime $p \equiv \pm 2 \pmod 5$ (so $q \equiv \pm 1 \pmod 5$, e.g. $q = 9$), the prime Frobenius $\tau(x) = x^p$ does not fix $\mathbb{F}_q$ and conjugates one root $\theta$ of $X^2 + X - 1$ to the other root $\delta = -1 - \theta = \theta^{-1}$.
   - **Counterexamples**: Taking $F = \mathbb{F}_9$ inside $E = \mathbb{F}_{9^6}$ (`p = 3`, $q = 9 \equiv 4 \pmod 5$):
     - Distinct roots $\theta \ne \delta$ of $X^2 + X - 1$ have $\Gamma\mathrm{L}(2, 9^6)$-equivalent graph subspaces $U_{f_\theta}, U_{f_\delta}$ via $(I_2, x \mapsto x^3)$, while failing $\mathrm{GL}(2, 9^6) \rtimes \mathrm{Gal}(E/F)$-equivalence (`Papers.arxiv_2212_13037.cmmz_gammaEquiv_mod_five_four_counterexample`).
     - In $\mathrm{P\Gamma L}(2, 9^6)$, the anti-diagonal coset $\mathcal{C}$ is nonempty and disjoint from $\mathcal{D}$, so $\mathrm{Aut}(L_f) \ne \mathcal{D}$ (`Papers.arxiv_2212_13037.cmmz_autGroup_mod_five_four_counterexample`).
   - **Amended Statements**: Both the relative versions ($\mathrm{GL} \rtimes \mathrm{Gal}$ / $\mathrm{PGL} \rtimes \mathrm{Gal}$ splitting on `Nat.card F % 5`) and the full versions ($\Gamma\mathrm{L}$ / $\mathrm{P\Gamma L}$ splitting on `ringChar F % 5`) are formalized in [`CMMZFamily.lean`](Papers/arxiv_2212_13037/CMMZFamily.lean) and [`CMMZAutGroup.lean`](Papers/arxiv_2212_13037/CMMZAutGroup.lean). In addition, `main.tex` line 561 writes $\theta^\tau = a^{q - q^3}$ instead of $(\theta^\tau)^q = a^{q - q^3}$ (yielding the same cube contradiction $(\theta^{\tau q})^3 = 1$).

3. **Section 4, Lemma 4.1 (`main.tex`, lines 675–678)**:
   - **Note**: The lemma asserts that for any $m$ and $\gcd(s, m) = 1$, $U_{b', s} = \{(x, x^{q^s} + b' x^{q^{s+m}})\}$ is $\mathrm{GL}(2, q^{2m})$-equivalent to $U_b = \{(x, x^q + b x^{q^{1+m}})\}$ for some $b \in \mathbb{F}_{q^{2m}}$, omitting the assumptions $s \in \{1, m - 1\}$ (for $m \in \{3, 4\}$, every coprime $1 \le s < m$ satisfies $s \in \{1, m - 1\}$) and, when $s = m - 1$, $b' \ne 0$ and $N_{q^{2m}/q^m}(b') \ne 1$.
   - **Counterexamples**: Over $F = \mathbb{F}_2$:
     - $m = 3, s = 2, b' = 1$ ($N_{64/8}(1) = 1$): `cmpz_unlabelled_lemma_norm_one_counterexample`.
     - $m = 3, s = 2, b' = 0$: `cmpz_unlabelled_lemma_zero_counterexample`.
     - $m = 5, s = 2, b' \ne 0, N_{1024/32}(b') \ne 1$: `cmpz_unlabelled_lemma_coprime_m5_counterexample`.
   - **Amended Statements**: Proved under the exact amended hypotheses (`s = 1` or `s = m - 1 ∧ b' ≠ 0 ∧ N(b') ≠ 1`, and its `m = 3 ∨ m = 4` specialization) in [`CMPZHelpers.lean`](Papers/arxiv_2212_13037/CMPZHelpers.lean).

4. **Section 4, Lemma 4.4 (`main.tex`, lines 751–813) and Theorem 4.5 proof (`main.tex`, lines 836, 874)**:
   - **Note**: Lemma 4.4 omits the hypotheses (a) $3 \le m$ (at $m = 2$, $2m - k = k$ cannot be eliminated simultaneously with $r_k r_{2m-k}^{q^k} = 0$ at line 795, and the `a = 0, d = 0` conclusion fails), (b) $N_{q^{2m}/q^m}(\delta) \ne 1 \lor N_{q^{2m}/q^m}(\theta) \ne 1$ (needed for denominator invertibility), and (c) explicit denominator nonvanishing $ax + g(x) \ne 0$ for all $x \in \mathbb{F}_{q^{2m}}^*$ in the displayed set equality (31). Line 766 also prints $ax + bg(x)$ instead of $ax + g(x)$, and in Theorem 4.5 line 836 prints $\tau \in \mathrm{Aut}(\mathbb{F}_{q^3})$ instead of $\tau \in \mathrm{Aut}(\mathbb{F}_{q^6})$ while Case 2 (line 874) invokes Lemma 4.4 before excluding norm $1$ (the statement of Theorem 4.5 itself holds unconditionally).
   - **Counterexamples**:
     - $m = 3, q = 2, \delta = \theta = 1$ ($N(1) = 1$) with $M = \left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right)$: `lemma_d_eq_zero_norm_one_m3_counterexample`.
     - $m = 2, q = 2, \delta = \theta = 1$ with $M = \left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right)$: `lemma_d_eq_zero_m2_counterexample`.
     - $m = 2, q = 3$, $\delta \ne 0$ with $N_{81/9}(\delta) \ne 1$, giving a counterexample to $r_1 r_3^3 = 0$ at `main.tex` line 795: `lemma_d_eq_zero_m2_proof_step_counterexample`.
   - **Amended Statements**: Formalized under $3 \le m$, $N(\delta) \ne 1 \lor N(\theta) \ne 1$, and both `pglAct` and denominator-guarded slope-set formulations in [`CMPZHelpers.lean`](Papers/arxiv_2212_13037/CMPZHelpers.lean). Theorems 4.5 and 4.9 are proved unconditionally for all $\delta, \theta \in E$ by handling the $N(\theta) = 1$ kernel obstruction directly before applying Lemma 4.4 ([`CMPZFamily6Equiv.lean`](Papers/arxiv_2212_13037/CMPZFamily6Equiv.lean), [`CMPZFamily8Equiv.lean`](Papers/arxiv_2212_13037/CMPZFamily8Equiv.lean)).

5. **Section 4, Theorems 4.7 (`main.tex`, lines 936–1017) and 4.10 (`main.tex`, lines 1134–1214)**:
   - **Note**: In the case $N_{q^{2m}/q^m}(\theta) = 1$ ($m \in \{3, 4\}$), both theorem statements claim $\mathrm{Aut}(L_f) = \mathcal{D}$ (diagonal matrices), because their Case 2 proofs invoke Lemma 4.4 to deduce $a = d = 0$ whenever $b \ne 0$ and then exclude $N_{q^{2m}/q^m}(\theta) = 1$ when $a = d = 0$. In fact, when $N_{q^{2m}/q^m}(\theta) = 1$, there is always a nonempty, $\mathcal{D}$-disjoint family $\mathcal{C}'$ of non-diagonal invertible matrices $\left(\begin{smallmatrix} a & 1 \\ 0 & d \end{smallmatrix}\right) \tau$ stabilizing $L_f$:
     - For $m = 3$: $a^{q^4 - q} = -(\tau \theta)^{1 + q^4}$ and $d^{q^2 + q + 1} = a^{q^2 + q + 1} (\theta / \tau \theta)^{q^2}$.
     - For $m = 4$: $a^{q^5 - q} = -(\tau \theta)^{1 + q^5}$ and $d^{q^3 + q^2 + q + 1} = a^{q^3 + q^2 + q + 1} (\theta / \tau \theta)^{q^3}$.
     (Notice also that Remark 4.8 explicitly emphasizes that $N_{q^{2m}/q^m}(\theta) = 1$ is included in Theorems 4.7 and 4.10.)
   - **Counterexamples**: Concrete stabilizers $\left[\left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right), 1\right] \in \mathrm{Aut}(L_{x^2 + x^{2^{1+m}}}) \setminus \mathcal{D}$ over $F = \mathbb{F}_2$ for $m = 3$ and $m = 4$ (`cmpz6_autGroup_norm_one_counterexample`, `cmpz8_autGroup_norm_one_counterexample`), plus general theorems `cmpz6_autGroup_ne_diag_of_norm_eq_one` and `cmpz8_autGroup_ne_diag_of_norm_eq_one` holding for every $\theta \ne 0$ with $N(\theta) = 1$.
   - **Amended Statements**: Full characterizations $\mathrm{Aut}(L_f) = \mathcal{D} \cup \mathcal{C}'$ (along with the relative $\mathrm{PGL} \rtimes \mathrm{Gal}$ version for $m = 3$) are proved in [`CMPZFamily6.lean`](Papers/arxiv_2212_13037/CMPZFamily6.lean) and [`CMPZFamily8.lean`](Papers/arxiv_2212_13037/CMPZFamily8.lean).

6. **Minor compiled notational slips**:
   - Line 174 writes $x \in \mathbb{F}_{q^n}^*$ inside the definition of the subspace $U_f$ (versus $x \in \mathbb{F}_{q^n}$).
   - Line 183 writes $x^{s_2 + m}$ instead of $x^{q^{s_2 + m}}$ in $U_{\theta, s_2}$.
   - Line 515 writes $\mathbb{F}_{q^5}^*$ instead of $\mathbb{F}_{q^6}^*$, and line 739 writes $\mathbb{F}_{q^6}^*$ instead of $\mathbb{F}_{q^8}^*$.
   - Line 1043 writes $\mathbb{F}_{q^{2m}}^*$ instead of $\mathbb{F}_{q^8}^*$, and lines 1071 and 1113 write $N_{q^8/q^4}(\theta)^\tau$ where the preceding line defines $\sigma = \tau|_{\mathbb{F}_{q^4}}$.

## Source & Attribution

- **Title**: *Equivalence and automorphism groups of two families of maximum scattered linear sets*
- **Author(s)**: Wei Tang, Yue Zhou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.13037v1 (`arXiv:2212.13037v1`); DOI: https://doi.org/10.1360/SSM-2022-0073; arXiv math.CO (2022) (staged snapshot: `main.tex`, `arXiv:2212.13037v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

All definitions and theorems are formalized inside `namespace Papers.arxiv_2212_13037` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers:

- **Projective lines & linear sets**: `ℙ E (Fin 2 → E)` (`Projectivization.linearSet`, `Projectivization.linearSetWeight`, `Projectivization.IsHScattered` from `PaperLib.LinearAlgebra.LinearSet.{Basic,MinimumSize,Evasive,CyclicSpread}`) and $q$-Frobenius maps (`Projectivization.qFrob`).
- **Semilinear groups**: `Matrix.GammaLinearGroup 2 E` and `Matrix.ProjectiveGammaLinearGroup 2 E` (`PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces`), together with the Galois subgroup $M\tau$ with $\tau \in \mathrm{Gal}(E/F)$.
- **Subfield lattices & quadratic characters**: `IntermediateField.frobeniusPow F E d` and finite-field norms (`PaperLib.FieldTheory.Finite.{SubfieldLattice,LinearizedPolynomial}`), plus the Legendre symbol characterization of $5$ (`TauCeti.legendreSym_five_eq_one_iff`).
- **Source discrepancies & witnesses**: Compiled-source statement discrepancies are documented in `## Formalization Notes` and backed by amended theorems and concrete finite-field counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2212_13037/ErrataWitnesses.lean). Note also Section 1's remark on Timpanella–Zini (`arXiv:2108.13082`, line 123) and the Section 3/4 scatteredness references of Csajbók–Marino–Polverino–Zanella, Csajbók–Marino–Zullo, and Marino–Montanucci–Zullo are background context rather than proved paper theorems; every lemma, proposition, and theorem proved in Sections 2–4 is formalized completely.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex` lines 90–105) | Linear sets $L_U, L_f$ in $\mathrm{PG}(1, q^n)$, weight, scattered linear maps, graph submodules | [`Defs.lean`](Papers/arxiv_2212_13037/Defs.lean) (`qPolyEval`, `qAdjointCoeffs`, `graphSubmodule`, `qLinearSet`, `slopeSet`, `IsScatteredLinearMap`) |
| Sections 1–2 (`main.tex` lines 167–178) | $\mathrm{GL}(2, q^n)$, $\Gamma\mathrm{L}(2, q^n)$, $\mathrm{P\Gamma L}(2, q^n)$, and $\mathrm{PGL} \rtimes \mathrm{Gal}$ actions, fractional-linear criterion, $\mathrm{Aut}(L_f)$ | [`SemilinearActions.lean`](Papers/arxiv_2212_13037/SemilinearActions.lean) (`pglAct`, `pglAct_qLinearSet_eq_iff`, `gammaEquiv`, `galGammaEquiv`, `pglEquiv`, `galPglEquiv`, `linearSetAutGroup`, `galLinearSetAutGroup`) |
| Section 2 (Lemmas 2.4, 2.5, 2.6) | Slope power sums (Lemma 2.4), repaired finite-field unit power sums (Lemma 2.5), and coefficient invariants $a_0$, $a_k a_{n-k}^{q^k}$, and cubic triples (Lemma 2.6) | [`PowerSumCriteria.lean`](Papers/arxiv_2212_13037/PowerSumCriteria.lean) (`sum_slope_pow_eq_of_qLinearSet_eq`, `sum_units_pow_eq`, `sum_units_zpow_eq`, `coeff_zero_eq_of_qLinearSet_eq`, `coeff_mul_frobenius_eq_of_qLinearSet_eq`), [`CoeffTripleInvariant.lean`](Papers/arxiv_2212_13037/CoeffTripleInvariant.lean) (`coeff_triple_eq_of_qLinearSet_eq`, `coeff_eq_of_qLinearSet_eq`) |
| Section 2 (Lemmas 2.1, 2.2, line 179) | Adjoint linear-set fiber equicardinality and $L_f = L_{\hat{f}}$, subspace-to-set implication, pseudoregulus converse separation | [`Preliminaries.lean`](Papers/arxiv_2212_13037/Preliminaries.lean) (`finrank_ker_qPolyEval_adjoint_sub`, `card_fiber_qPolyEval_eq_adjoint`, `qLinearSet_qPolyEval_adjoint`, `pglEquiv_of_gammaEquiv`, `galPglEquiv_of_galGammaEquiv`, `not_gammaEquiv_id_frobeniusPow_counterexample`) |
| Section 2 (Lemma 2.3) | CMPZ subspace $\Gamma\mathrm{L}$-equivalence criterion | [`CMPZSubspaceEquiv.lean`](Papers/arxiv_2212_13037/CMPZSubspaceEquiv.lean) (`cmpzMap`, `cmpz_gammaEquiv_iff`) |
| Section 3 (Lemma 3.1) | Quadratic character of $5$, subfield placement of roots of $X^2 + X - 1$, and $x_1^{2q-1} = x_2^{2q-1}$ | [`CMMZPrelims.lean`](Papers/arxiv_2212_13037/CMMZPrelims.lean) (`isSquare_five_iff_natCard_mod_five`, `mem_bot_of_sq_add_eq_one`, `mem_frobeniusPow_two_sdiff_bot_of_sq_add_eq_one`, `eq_two_of_natCard_mod_five_zero_of_sq_add_eq_one`, `pow_two_mul_natCard_sub_one_eq_iff`) |
| Section 3 (Lemmas 3.2, 3.3, Theorem 3.4) | CMMZ map $f_\theta(x) = x^q + x^{q^3} + \theta x^{q^5}$, inverse map, $\Gamma\mathrm{L}$/$\mathrm{GL} \rtimes \mathrm{Gal}$ equivalence and rigidity, single $\mathrm{P\Gamma L}$-class | [`CMMZFamily.lean`](Papers/arxiv_2212_13037/CMMZFamily.lean) (`cmmzMap`, `cmmzInvMap`, `cmmz_galGammaEquiv_of_mod_five_two_three`, `cmmz_gammaEquiv_of_mod_five_two_three`, `cmmz_eq_of_galGammaEquiv_of_mod_five`, `cmmz_eq_of_gammaEquiv_of_char_mod_five`, `cmmz_galPglEquiv`, `cmmz_pglEquiv`) |
| Section 3 (Theorem 3.5) | Full $\mathrm{P\Gamma L}$ (`ringChar F % 5`) and relative $\mathrm{PGL} \rtimes \mathrm{Gal}$ (`Nat.card F % 5`) automorphism groups $\mathcal{D}$ and $\mathcal{D} \cup \mathcal{C}$ of the CMMZ linear set | [`CMMZAutGroup.lean`](Papers/arxiv_2212_13037/CMMZAutGroup.lean) (`cmmz_autGroup_eq_union`, `cmmz_galAutGroup_eq_diag_of_mod_five`, `cmmz_galAutGroup_eq_union_of_mod_five`, `cmmz_autGroup_eq_diag_of_char_mod_five`, `cmmz_autGroup_eq_union_of_char_mod_five`) |
| Section 4 (Lemmas 4.1–4.4) | Repaired $s = 1$ reduction for $\mathscr{F}_{2m}$ (Lemma 4.1), degree-6 and degree-8 power-sum invariants (Lemmas 4.2 and 4.3), inverse coefficients, and amended Lemma 4.4 | [`CMPZHelpers.lean`](Papers/arxiv_2212_13037/CMPZHelpers.lean) (`cmpz_glEquiv_one_of_eq_one_or_eq_sub_one`, `cmpz_glEquiv_one_of_three_or_four`, `cmpz_six_norm_coeff_eq_of_qLinearSet_eq`, `cmpz_eight_coeff_eq_of_qLinearSet_eq`, `cmpz_pgl_offdiag_zero_of_norm_ne_one`, `cmpz_pgl_offdiag_zero_of_norms_ne_one`) |
| Section 4 (Theorem 4.5) | Equivalence criterion for degree-6 CMPZ linear sets $x^q + \delta x^{q^4}$ | [`CMPZFamily6Equiv.lean`](Papers/arxiv_2212_13037/CMPZFamily6Equiv.lean) (`cmpz6_pglEquiv_iff`, `cmpz6_galPglEquiv_iff`) |
| Section 4 (Theorem 4.7) | Automorphism group of degree-6 CMPZ linear sets (`N ≠ 1` and repaired `N = 1` with $\mathcal{C}'$) | [`CMPZFamily6.lean`](Papers/arxiv_2212_13037/CMPZFamily6.lean) (`cmpz6_autGroup_eq_union_of_norm_ne_one`, `cmpz6_autGroup_eq_union_of_norm_eq_one`, `cmpz6_autGroup_ne_diag_of_norm_eq_one`, `cmpz6_galAutGroup_eq_union_of_norm_ne_one`, `cmpz6_galAutGroup_eq_union_of_norm_eq_one`) |
| Section 4 (Theorem 4.9) | Equivalence criterion for degree-8 CMPZ linear sets $x^q + \delta x^{q^5}$ | [`CMPZFamily8Equiv.lean`](Papers/arxiv_2212_13037/CMPZFamily8Equiv.lean) (`cmpz8_pglEquiv_iff`, `cmpz8_galPglEquiv_iff`) |
| Section 4 (Theorem 4.10) | Automorphism group of degree-8 CMPZ linear sets (`N ≠ 1` and repaired `N = 1` with $\mathcal{C}'$) | [`CMPZFamily8.lean`](Papers/arxiv_2212_13037/CMPZFamily8.lean) (`cmpz8_autGroup_eq_union_of_norm_ne_one`, `cmpz8_autGroup_eq_union_of_norm_eq_one`, `cmpz8_autGroup_ne_diag_of_norm_eq_one`) |
| Formalization notes & non-vacuity witnesses | Finite-field counterexamples on `ZMod p` / `GaloisField p n` and joint-satisfiability witnesses | [`ErrataWitnesses.lean`](Papers/arxiv_2212_13037/ErrataWitnesses.lean) |
| Top-level umbrella | Public re-export of all 15 modules | [`../arxiv_2212_13037.lean`](Papers/arxiv_2212_13037/) |
