# Periodic Expansion of One by Salem Numbers (`arXiv:2206.06675`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shigeki Akiyama and Hachem Hichri, *Periodic expansion of one by Salem numbers*, `arXiv:2206.06675` (*Ergodic Theory and Dynamical Systems*).

## Source & Attribution

- **Title**: *Periodic expansion of one by Salem numbers*
- **Author(s)**: Shigeki Akiyama, Hachem Hichri
- **Copyright**: Copyright © 2022 Shigeki Akiyama, Hachem Hichri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06675 (`arXiv:2206.06675v5`); DOI: https://doi.org/10.1017/etds.2022.66; *Ergodic Theory and Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - Formalizes the theorems, lemmas, propositions, and open conjectures across the Introduction, Section 2 (Preliminary), Section 3 (Our strategy), Section 4 (Proof of Theorem 1 and Proof of Theorem 2), Section 5 (Four dimensional discretized rotation), Appendix 1, and Appendix 2 of `SalemParryFRev.tex` (`arXiv:2206.06675`; version-pinned metadata is not bundled in `SOURCE_LICENSE.txt`), stating asymptotic density bounds on `ProbabilityTheory.lowerAsymptoticDensity` and `ProbabilityTheory.HasAsymptoticDensity`.
  - **Remark 6 (`SalemParryFRev.tex:485–536`)**: `main_explicit` proves the explicit positive lower density bound $(60000 (d/2)^3 \pi)^{-(d/2 - 1)}$ directly via `perturbation_coeff_bounds`, rather than Remark 6's $(3d)^{-d}$ estimate.
  - **Section 4 & Appendix 1 cell descriptions (`SalemParryFRev.tex:750–999`, `1217–1265`)**: explicit closed-form piecewise inequalities are formalized for $\mathcal{R}_1$ (`regionR1`, `exists_inStr2Cell_R1_iff`) and $\mathcal{L}_1$ (`regionL1`), while all 40 multiplier polynomials $R_1, \dots, R_{33}, L_1, \dots, L_7$ are represented by their exact coefficients and certified directly on the 320-trapezoid cover via `inStr2Cell` and `checkTrap_sound` (`SexticCertificate.lean`), omitting the separate explicit descriptions of $\mathcal{R}_2, \dots, \mathcal{R}_{33}, \mathcal{L}_2, \dots, \mathcal{L}_7$ and the Appendix 1 degree-412 singleton polynomial computation (`SalemParryFRev.tex:1262–1264`).
  - The three open conjectures in Section 5 (`Conjecture 8`, `Conjecture 9`, and `Conjecture 10`) are formalized as explicit `Prop` definitions (`DiscretizedRotation4DPeriodicConjecture`, `DiscretizedRotation4DAlmostEverywhereConjecture`, `SexticSalemParryDensityOneConjecture`) without asserting them as axioms.
  - Empirical remarks on finite computer searches (Section 4 Remark on 23,899 sextic Salem numbers, `SalemParryFRev.tex:1002–1025`) are observational prose rather than formal theorems and are omitted.
  - Two minor statement discrepancies in the source text are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Structure (`namespace Papers.arxiv_2206_06675`)

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Introduction & §2 (Preliminary) | [`Basic.lean`](Papers/arxiv_2206_06675/Basic.lean) | `betaExpansionOneDigit`, `IsMinimalPeriodic`, `IsParryNumber`, `IsSimpleParryNumber`, `lowerAsymptoticDensity_le_of_eventually_mem`, `infinite_of_lowerAsymptoticDensity_pos`, `not_isSimpleParryNumber_of_isSalem`, `betaExpansionOneDigit_eq_of_selfLex` |
| §3 (Our strategy) | [`ShiftedAdditionWord.lean`](Papers/arxiv_2206_06675/ShiftedAdditionWord.lean) | `shiftedAdditionWord`, `lemma_str1`, `lemma_str2`, `lemma_str2_any_deg`, `lemma_str2_minimal_period_counterexample` |
| §2 (Salem trace & conjugates) | [`SalemTrace.lean`](Papers/arxiv_2206_06675/SalemTrace.lean) | `even_natDegree_minpoly_int`, `minpoly_int_reverse_eq`, `salemTracePoly`, `salem_minpoly_factorization`, `salem_unit_roots_multiplicatively_independent`, `salem_angles_linearIndependent_rat`, `isSalem_pow` |
| §2 & §4 (Torus equidistribution) | [`TorusEquidistribution.lean`](Papers/arxiv_2206_06675/TorusEquidistribution.lean) | `IsNonresonantShift`, `hasAsymptoticDensity_box_visit`, `foldHalf`, `cosParam`, `volume_torus_symmetric_subset_eq_four_mul`, `volume_torus_symmetric_subset_eq_lintegral_cosParam` |
| §4 (Interlacing & perturbation) | [`Interlacing.lean`](Papers/arxiv_2206_06675/Interlacing.lean) | `trigRecipPoly`, `lemma_circle`, `interlacingPoly`, `interlacingAngle`, `perturbation_coeff_bounds` |
| §4 (Proof of Theorem 1) | [`GeneralDegree.lean`](Papers/arxiv_2206_06675/GeneralDegree.lean) | `main_explicit`, `main` (Theorem 1) |
| §4 & Appendix 1 (Period cells) | [`SexticCells.lean`](Papers/arxiv_2206_06675/SexticCells.lean) | `polyR`, `polyL`, `polyRL`, `sexticTriples`, `inStr2Cell`, `inStr2Cell_imp_isMinimalPeriodic`, `regionR1`, `regionL1`, `exists_inStr2Cell_R1_iff`, `appendix1_endpoint_typo_out_of_bounds`, `appendix1_singleton_not_in_L6_L7` |
| §4 & Appendix 1 (Partition data) | [`SexticCertificateData.lean`](Papers/arxiv_2206_06675/SexticCertificateData.lean) | `VerifiedTrapezoid`, `verifiedTrapsPart1`, `verifiedTraps40`, `verifiedTraps40_def` |
| §4 & Appendix 1 (Rational enclosures) | [`SexticCosineBounds.lean`](Papers/arxiv_2206_06675/SexticCosineBounds.lean) | `gridScale`, `angleScale`, `weightScale`, `cosBoundsScaled`, `cosBoundsScaled_sound`, `arccos_lower_of_cos_ge`, `arccos_upper_of_cos_le`, `sqrt_four_sub_bounds` |
| §4 & Appendix 1 (Trapezoid quadrature) | [`SexticQuadrature.lean`](Papers/arxiv_2206_06675/SexticQuadrature.lean) | `trapSet`, `isClosed_trapSet`, `measurableSet_trapSet`, `integral_inv_sqrt_four_sub_sq`, `integral_id_div_sqrt_four_sub_sq`, `trapSet_lintegral_ge` |
| §4 & Appendix 1 (Torus cover certificate) | [`SexticCertificate.lean`](Papers/arxiv_2206_06675/SexticCertificate.lean) | `trapWeightSum`, `checkTrap`, `trapNonOverlap`, `verifyAllTraps`, `verifyAllTraps_eq_true`, `checkTrap_sound`, `trapNonOverlap_sound`, `verifiedTraps_torus_volume_gt_half` |
| §4 (Proof of Theorem 2) | [`SexticDensity.lean`](Papers/arxiv_2206_06675/SexticDensity.lean) | `main2` (Theorem 2), `main2_parry` |
| §5 (4D discretized rotation) | [`DiscretizedRotation.lean`](Papers/arxiv_2206_06675/DiscretizedRotation.lean) | `discretizedRotation4D`, `shiftedAdditionStep`, `discretizedRotation4D_bijective`, `periodic_iff_bounded_discretizedRotation4D`, `not_bddAbove_orbit_zero_diagonal`, `DiscretizedRotation4DPeriodicConjecture`, `DiscretizedRotation4DAlmostEverywhereConjecture`, `SexticSalemParryDensityOneConjecture`, `period_cell_satisfies_lemma_str2`, `period_cell_witness_twelve_L1` |
| Appendix 2 (Well-posed sextic Salem) | [`WellPosedSextic.lean`](Papers/arxiv_2206_06675/WellPosedSextic.lean) | `sexticSalemPoly`, `sexticTracePoly`, `IsWellPosedSexticSalem`, `lemma_salem_6_of_t3`, `proposition_expansion_of_regular` |

## Formalization Notes

The following minor discrepancies were identified when formalizing `SalemParryFRev.tex` (`arXiv:2206.06675`):

1. **Minimal period versus eventual period in Lemma 4 (`SalemParryFRev.tex:339–366`)**
   - **Discrepancy**: In the Introduction (`SalemParryFRev.tex:88–90`), an infinite word $x_1 x_2 \dots$ is called *$(m, p)$-periodic* when written as $x_1 \dots x_m (x_{m+1} \dots x_{m+p})^\infty$ with **minimal** $m$ and $p$. Lemma 4 states that $d_\beta(1)$ is $(1, 2n+1)$-periodic (whereas Lemma 3 at `SalemParryFRev.tex:237–251` genuinely achieves minimal period $2n+1$ because strict bounds $u < g_i < v$ rule out proper divisors of $2n+1$). Under Lemma 4, $g_i = 1$ boundary cases are permitted, and the shifted-addition proof constructs a word with preperiod $1$ and period $2n+1$, so $d_\beta(1)$ is $(1, 2n+1)$-eventually-periodic, meaning its minimal period $p$ divides $2n+1$ rather than necessarily equaling $2n+1$.
   - **Counterexample**: For $n = 1$ and $f(x) = x^4 - 6x^3 - 5x^2 - 6x + 1 = (x^2 - 7x + 1)(x^2 + x + 1)$, the dominant real root $\beta = (7 + 3\sqrt{5})/2 \approx 6.8541$ satisfies all hypotheses of Lemma 4 (which explicitly applies to any monic $f \in \mathbb{Z}[x]$ of degree $2n+2$, not only Salem minimal polynomials; `SalemParryFRev.tex:232–234`) with $u = 1/2$, $v = 3/5$, and $g_1 = 1$, yet $d_\beta(1) = 6(5)^\infty$ has minimal period $p = 1 < 3 = 2n+1$. Formalized in `Papers.arxiv_2206_06675.lemma_str2_minimal_period_counterexample` ([`ShiftedAdditionWord.lean`](Papers/arxiv_2206_06675/ShiftedAdditionWord.lean)).
   - **Repaired statement**: `lemma_str2` ([`ShiftedAdditionWord.lean`](Papers/arxiv_2206_06675/ShiftedAdditionWord.lean)) proves that $d_\beta(1)$ is $(1, 2n+1)$-eventually-periodic and $(1, p)$-minimal-periodic for some divisor $p \mid 2n+1$ with $1 \le p$ (and `lemma_str1` proves exact minimal $(1, 2n+1)$-periodicity for Lemma 3).

2. **Typographical denominator in Appendix 1 boundary endpoint (`SalemParryFRev.tex:1261`)**
   - **Discrepancy**: Line 1261 states that $(\alpha_1, \alpha_2) = ((11 + \sqrt{2})/7, (11 - \sqrt{2})/2)$ is the common boundary endpoint of the cells for $L_6$ and $L_7$ in $(-2, 2)^2$. Because $(11 - \sqrt{2})/2 \approx 4.7929 > 2$ lies outside $(-2, 2)$, the second coordinate has denominator $7$, i.e., $((11 + \sqrt{2})/7, (11 - \sqrt{2})/7)$.
   - **Counterexample & repaired statement**: `Papers.arxiv_2206_06675.appendix1_endpoint_typo_out_of_bounds` verifies $(11 - \sqrt{2})/2 > 2$, and `Papers.arxiv_2206_06675.appendix1_singleton_not_in_L6_L7` ([`SexticCells.lean`](Papers/arxiv_2206_06675/SexticCells.lean)) verifies that $((11 + \sqrt{2})/7, (11 - \sqrt{2})/7)$ lies in $(-2, 2)^2$ with $y < x$ and belongs to neither $\mathcal{L}_6(\varepsilon)$ nor $\mathcal{L}_7(\varepsilon)$ for any $\varepsilon \ge 0$.
