# Formalization of `arXiv:2208.07610v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, and
Peter D. Grünwald, *E-statistics, group invariance and anytime-valid testing* (`arXiv:2208.07610v2`,
*The Annals of Statistics*, 2024, DOI `10.1214/24-aos2394`).

## Source & Attribution

- **Title**: *E-statistics, group invariance and anytime-valid testing*
- **Author(s)**: Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald
- **Copyright**: Copyright © 2024 Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07610 (`arXiv:2208.07610v2`, `main.tex`); DOI: https://doi.org/10.1214/24-aos2394; *The Annals of Statistics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and analytical
counterexample in `main.tex` (`arXiv:2208.07610v2`) is formalized inside
`namespace Papers.arxiv_2208_07610` and exported via `Papers/arxiv-2208.07610.lean`. All proofs
depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external conjectures. Several repairable discrepancies found in `main.tex`
(including sharp hypotheses and formal counterexamples) are documented in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Sections / Labels (`main.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| `EStatistics.lean` | §§2.3, 2.4, 3.1, 6.1 (`eq:def_evalue_intro`, `eq:grow_objective`, `eq:relative_grow_objective`, `eq:kl_is_quasi_invariant`, `thm:relgrow_is_grow`) | Composite e-statistics, GROW/REGROW objectives, mixture KL quasi-invariance, equivalence of GROW and REGROW for group-invariant models (`isRelGrowEStatistic_iff_isGrowEStatistic`). |
| `GrowDuality.lean` | §2.4 (`theo:ghk_theo1`, `eq:whattominimize`) | Strong KL–GROW minimax duality (`ghk_theo1`, `ghk_theo1_rnDeriv`, `ghk_theo1_simple_marginal`), sharpness counterexample on $\mathbb{N}$ (`ghk_theo1_missing_klDiv_finiteness_counterexample`), and finite-group witness. |
| `Amenability.lean` | §§2.2, 6.2 (`lem:prior_sequence_existence`, `lem:first_term_bound`, `lem:second_term_bound`) | Right Følner sequences, Bondar's Condition A1, almost right-invariant probability measures, modular Haar identities, and technical Lemmas 2–4 (`exists_prior_sequences_of_amenable`, `first_term_bound`, `second_term_bound`). |
| `GroupFactorization.lean` | §§2.2, 3.1, 6 (`ass:summary_topological`, `rem:dominated_models_left_invariant`, `eq:papi_wijsman`) | Proper free actions, quotient topology, Bondar's Borel cross-section factorization (`exists_bondarEquiv`), Bourbaki multiplier reduction, and Wijsman's representation (`wijsman_representation`). |
| `MatrixActions.lean` | §3.1 (`ass:summary_topological`) | `GL(d)` and `AL(d)` actions on real matrices, Lebesgue multipliers, counterexamples to freeness/properness of `AL(d)` on linear-rank-`d` matrices, and sharp repair on `FullAffineRankMatrix`. |
| `InvarianceSufficiency.lean` | §3.1, Appendix (`theo:stein_invariantly_sufficient`, `prop:max_inv_suff_kl_equivalence`, `cor:e-statistic-sufficiency`) | Maximal invariants, invariant models, finite-group Wijsman/KL duality, Fisher–Neyman sufficiency, finite-group Stein quotient (`finiteGroup_stein_quotient`), and algebraic factorization helpers. |
| `SteinSufficiency.lean` | §2.2, Appendix (`theo:stein_invariantly_sufficient`, `prop:max_inv_suff_kl_equivalence`, `cor:e-statistic-sufficiency`, `ex:t-test`) | Locally compact Haar-measure Wijsman RN theorem (`wijsman_rnDeriv_ae_eq_locallyCompact`), callback-free locally compact Stein sufficiency (`stein_invariantly_sufficient_locallyCompact`), KL equivalence (`maxInv_suff_klDiv_eq_locallyCompact`), Corollary 12 GROW/REGROW optimality (`eStatistic_sufficiency_locallyCompact`), and noncompact `ScaleGroup` t-test instantiation (`scaleTTest_steinSufficiency_grow_regrow`). |
| `MainTheorem.lean` | §§3.1, 6.2 (`theo:main_theorem`, `cor:main_corollary`, `cor:also_regrow`) | Complete proof of Theorem 2 (`main_theorem_kl_inf_eq`, `main_theorem_kl_inf_eq_of_bondarAmenable`), Corollary 3 (`main_corollary_grow`), and Corollary 5 (`also_regrow_of_moment`). |
| `MainTheoremApplications.lean` | §§3.1, 4.1, 6.2 | Data-processing pushforward of $(1+\varepsilon)$ LLR moments (`integrable_abs_llr_map_rpow`), full intended-domain instantiations for the scale-invariant t-test (`scaleTTest_main_theorem_grow_regrow`) and `LT⁺(d)` multivariate normal test (`ltPosGaussian_main_theorem_grow_regrow`), plus `bound_for_A_mct_integrability_counterexample`. |
| `SequentialAndCounterexample.lean` | §§2.2, 2.3, 3.2, Appendix B (`prop:grow_also_av`, `prop:main_sequential_result`, `ex:t-test`, `eq:ttesthaar`, `sec:filtration_counterexample`) | Sequential maximal-invariant filtration, test martingale property (`isTestMartingale_maxInvLRProcess`), anytime validity and optional stopping (`maxInvLRProcess_anytime_valid`, `maxInvLRProcess_isEVariable_stoppedValueExt`), t-test right-Haar Bayes factor, and analytical Appendix B counterexample (`one_lt_integral_counterexampleStoppedTildeT`, `not_isEVariable_counterexampleStoppedTildeT`). |
| `LowerTriangular.lean` | §4.1, Appendix D (`sec:lower_triang`, `prop:triangular_maxinv_distr`) | `LT⁺(d)` group structure, left Haar measure and modular character, parameter maximal invariant, Bartlett decomposition law, and Cholesky reconstruction `choleskyOneAddOuter`. |
| `TriangularLikelihoodRatio.lean` | §4.1, Appendix D (`lem:submit`, `eq:lr_lower_triang`, `prop:triangular_maxinv_distr`) | Marginal density of the triangular maximal invariant (`map_triangularMaxInv_eq_withDensity`), likelihood ratio formulas (`triangularMaxInv_likelihoodRatio`, `sampleMaxInv_likelihoodRatio`), and sample-size threshold lemmas (`not_posDef_unbiasedSampleCov_of_le`, `witness_unbiasedSampleCov_dim_two_no_cholesky`). |
| `KummerMGF.lean` | Appendix D.2 (`sec:deriv-likel-ratios`) | Chi and Bartlett diagonal MGF identities via Kummer confluent hypergeometric functions `₁F₁` and `U` (`bartlettDiag_mgf_eq_kummerM`, `bartlettDiag_mgf_eq_kummerU`, `prod_bartlettCoordinateMeasure_mgf_eq`) and subscript-mismatch witness (`bartlettDiag_mgf_degree_lt_succ_witness`). |
| `LinearRegression.lean` | §4.2 (`sec:regression`) | Scale-shift amenable subgroup `RegScaleShiftGroup`, embedding into `AL(d)`, conditional regression model invariance, orthonormal complement matrix `regOrthMatrix`, and maximal invariant `regMaxInvStat`. |
| `LinearRegressionDensity.lean` | §4.2 (`sec:regression`) | Spherical conditional density of `U_n = A^T Y_n / ‖A^T Y_n‖` via the Bhowmik–King confluent hypergeometric formula (`regSphereDirection_hasDensity_uniformSphereMeasure`, `regSphereDirection_hasDensity_toSphere_regOrthMatrix`). |
| `CompositeInvariant.lean` | §3.3 (`sec:comp-invar-hypoth`, `prop:composite_invariant_grow`, `cor:composite`, `cor:delta_fixed_prior`) | Prior-mixed kernels, composite-invariant KL minimization and GROW/REGROW both in abstract `hmain` form and directly wired to Theorem 2 (`composite_invariant_kl_inf_eq_of_main_theorem`, `composite_invariant_grow_of_main_theorem`, `delta_fixed_prior_grow_and_relGrow_of_main_theorem`), plus the REGROW counterexample (`not_relGrow_cor_composite_when_delta_composite`). |
| `CompositeInvariantExamples.lean` | §§5.1, 5.2 (`sec:discussion`, `sec:ameneyourself`) | Hotelling $T^2$ invariance and relation to triangular maximal invariants, disproof of a single sphere prior at $d = 2, n = 3$ (`not_exists_sphere_prior_eq_hotellingT2_lr_d2_n3`), and essential uniqueness across multiple group representations (`two_group_representations_grow_ae_eq_on_attaining`, `two_group_representations_grow_ae_eq_of_subsingleton`) with a non-isomorphic two-group witness (`exists_nonisomorphic_two_group_representations_grow_ae_eq`). |

## Formalization Notes

All references below are to `main.tex` of `arXiv:2208.07610v2` (Muriel Felipe Pérez-Ortiz, Tyron Lardy,
Rianne de Heide, and Peter D. Grünwald, *E-statistics, group invariance and anytime-valid testing*,
*The Annals of Statistics*, 2024, DOI `10.1214/24-aos2394`).

1. **Componentwise KL finiteness in Theorem 1 (`theo:ghk_theo1`, `main.tex`, Section 2.4)**
   - **Discrepancy**: The restated composite-after-reduction KL–GROW duality theorem omits the
     componentwise KL finiteness condition
     $\forall \theta_1 \in \Theta_1,\ \mathrm{KL}(\mathbf{Q}_{\theta_1}^{V_n}, \mathbf{\Pi}_0^{\star\theta_0}\mathbf{P}_{\theta_0}^{V_n}) < \infty$
     (present in Section 4.3 of Grünwald, de Heide, and Koolen). Without it, an alternative
     component $Q_1 \ll P^*$ with $\mathrm{KL}(Q_1, P^*) = \infty$ forces every mixture putting
     positive mass on $Q_1$ to have infinite KL, so $\Pi_1^\star = \delta_0$ uniquely achieves the
     finite minimum while $q^*/p^*$ vanishes $Q_1$-a.e. and fails to be GROW.
   - **Counterexample**: `Papers.arxiv_2208_07610.ghk_theo1_missing_klDiv_finiteness_counterexample`
     (in `GrowDuality.lean`, on $\mathbb{N}$ with $P_0(n) = 2^{-(n+1)}$, $Q_0 = \delta_0$,
     $Q_1(n) \propto n^{-2}$ for $n \ge 1$).
   - **Repair**: `Papers.arxiv_2208_07610.ghk_theo1` and `Papers.arxiv_2208_07610.ghk_theo1_rnDeriv`
     explicitly assume componentwise KL finiteness; in the simple-after-reduction case
     (`Papers.arxiv_2208_07610.ghk_theo1_simple_marginal`), it holds automatically from the finite
     KL minimum.

2. **Appendix B prior variance prose (`main.tex`, Appendix B)**
   - **Discrepancy**: In Appendix B of `main.tex`, the prose describes the prior on $\delta_1$ as
     normal with "variance $\kappa$", whereas the displayed integral immediately below and the closed
     form $\tilde{T}_2$ use variance $\kappa^2$.
   - **Formalization**: `Papers.arxiv_2208_07610.tTestMixedBF_one_eq_one` and
     `Papers.arxiv_2208_07610.tTestMixedBF_two_eq_tildeT2` (in `SequentialAndCounterexample.lean`)
     use prior variance $\kappa^2$ matching the displayed integral and closed form.

3. **Sample-size threshold in Lemma 1 (`sec:lower_triang`, `lem:submit`, `main.tex`, Section 4.1)**
   - **Clarification**: Section 4.1 of `main.tex` states $n \ge d + 1$ in the surrounding prose,
     though Lemma 1 (`lem:submit`) does not repeat this hypothesis explicitly. For $n \le d$, the
     unbiased sample covariance $\bar{V}_n$ is singular and admits no Cholesky factorization in
     $\mathrm{LT}^+(d)$ (`not_posDef_unbiasedSampleCov_of_le`, `no_cholesky_unbiasedSampleCov_of_le`,
     `witness_unbiasedSampleCov_dim_two_no_cholesky` in `TriangularLikelihoodRatio.lean`), so
     `sampleMaxInv_likelihoodRatio` states `eq:lr_lower_triang` explicitly under $n > d$ ($n \ge d + 1$).

4. **Unconditional REGROW claim in Corollary 8 (`cor:composite`, `main.tex`, Section 3.3)**
   - **Discrepancy**: Claims that $T^\star(X^n)$ is both GROW and *relatively GROW* (REGROW) for
     the composite-invariant problem (`eq:target_composite_problem`). While $G$-invariance makes the
     oracle best growth constant in $g$, it need not be constant across $\delta_1 \in \Delta_1$.
   - **Counterexample**: `Papers.arxiv_2208_07610.not_relGrow_cor_composite_when_delta_composite`
     (in `CompositeInvariant.lean`, on $G = \mathrm{Unit}$, $\Delta_0 = \mathrm{Unit}$,
     $\Delta_1 = \mathrm{Fin}\ 2$, $\Omega = \mathrm{Fin}\ 3$) satisfies all hypotheses of
     `prop:composite_invariant_grow` and has $T^\star$ GROW, yet $T^\star$ is not REGROW.
   - **Repair**: `Papers.arxiv_2208_07610.composite_invariant_grow` proves GROW unconditionally;
     `composite_invariant_relGrow_of_const_oracle` and `composite_invariant_relGrow_of_subsingleton`
     establish REGROW when oracle best growth is constant across $\Delta_1$ (and
     `delta_fixed_prior_grow_and_relGrow` proves both GROW and REGROW for `cor:delta_fixed_prior`).

5. **Single-prior representation of Hotelling's $T^2$ likelihood ratio at $d = 2, n = 3$ (`sec:ameneyourself`, `main.tex`, Section 5.1)**
   - **Discrepancy**: States that Giri, Kiefer, and Stein (1963) write the $d = 2, n = 3$ Hotelling
     $T^2$ likelihood ratio as an integral over the lower-triangular likelihood ratio
     (`eq:lr_lower_triang`) with a proper prior on $\Delta = \{\delta \in \mathbb{R}^2 : \|\delta\|^2 = \gamma\}$.
     Giri–Kiefer–Stein only construct cutoff-dependent priors on each level set; for every
     $r \neq 0$, no single probability measure on the sphere of radius $r$ integrates the
     lower-triangular likelihood ratio to the Hotelling $T^2$ likelihood ratio.
   - **Counterexample**: `Papers.arxiv_2208_07610.not_exists_sphere_prior_eq_hotellingT2_lr_d2_n3`
     (in `CompositeInvariantExamples.lean`).
   - **Repair**: `Papers.arxiv_2208_07610.coarser_invariant_grow_of_kl_eq` formalizes the exact
     KL-equality condition under which a coarser invariant likelihood ratio is GROW.

6. **Monotone convergence step in the proof of Theorem 2 (`sec:proof-main-theorem`, Bound for A, `main.tex`, Section 6.2)**
   - **Discrepancy**: Deduces $-\mathbf{Q}^m[\log \mathbf{P}_m^h\{h \in L_i\}] \to 0$ as
     $L_i \uparrow G$ via the monotone convergence theorem without verifying initial integrability of
     $-\log \mathbf{P}_m^h\{h \in L_1\}$.
   - **Counterexample**: `Papers.arxiv_2208_07610.bound_for_A_mct_integrability_counterexample` (in
     `MainTheoremApplications.lean`) constructs a Haar-dominated model on
     $(\mathrm{Multiplicative}\,\mathbb{R}) \times \mathbb{N}$ with $\mathbf{P}_1 = \mathbf{Q}_1$
     (so $\mathrm{KL} = 0$ and all $(1 + \varepsilon)$ LLR moments are finite) where
     $-\int \log \mathbf{P}_k^H(L)\,d\mathbf{Q}^M = \infty$ for every compact subset $L$.
   - **Repair**: `Papers.arxiv_2208_07610.main_theorem_kl_inf_eq` (in `MainTheorem.lean`) proves
     Theorem 2 unconditionally under the paper's stated hypotheses by truncating the A-region to
     $E_i = \{m \mid \frac{1}{2} \le \mathbf{P}_m^H(L_i)\}$ and absorbing $E_i^c$ into the B-region
     controlled by Hölder's inequality and the $(1 + \varepsilon)$ LLR moment hypothesis.

7. **Subscript mismatch in the Bartlett diagonal MGF display (`sec:deriv-likel-ratios`, `main.tex`, Appendix D.2)**
   - **Discrepancy**: After defining $k_i = (m + 1) - i + 1$ for $\mathbf{P}_{m+1}^T$, the display
     prints $\mathbf{P}_m^T[\mathrm{e}^{a_{ii} T_{ii}}]$ (subscript $m$ rather than $m + 1$) equal to
     the $k_i$-degree-of-freedom integral.
   - **Counterexample**: `Papers.arxiv_2208_07610.bartlettDiag_mgf_degree_lt_succ_witness` (in
     `KummerMGF.lean`) proves that at $d = 2, m = 2, i = 1, a = 1$, the $\mathbf{P}_m^T$ expectation
     is strictly smaller than the printed $k_i$ integral.
   - **Repair**: `Papers.arxiv_2208_07610.bartlettDiag_mgf_eq_integral`,
     `bartlettDiag_mgf_eq_kummerM`, and `bartlettDiag_mgf_eq_kummerU` establish the exact identities
     for $\mathbf{P}_{m+1}^T$.

8. **Matrix dimensions of $\boldsymbol{A}_n$ in linear regression (`sec:regression`, `main.tex`, Section 4.2)**
   - **Discrepancy**: Prose describes $\boldsymbol{A}_n$ as an "$(n - d) \times n$ matrix whose columns form an
     orthonormal basis for the orthogonal complement of the column space of $\boldsymbol{Z}_n$", immediately
     followed by $\boldsymbol{A}_n' \boldsymbol{A}_n = I^{n-d}$, $\boldsymbol{A}_n \boldsymbol{A}_n' = I^n - \boldsymbol{Z}_n (\boldsymbol{Z}_n' \boldsymbol{Z}_n)^{-1} \boldsymbol{Z}_n'$,
     and $\boldsymbol{A}_n' Y^n$. For the matrix products to conform and the columns to lie in
     $\mathbb{R}^n$, $\boldsymbol{A}_n$ has dimensions $n \times (n - d)$.
   - **Repair**: `Papers.arxiv_2208_07610.regOrthMatrix` (in `LinearRegression.lean`) constructs
     $\boldsymbol{A}_n$ of shape $n \times (n - d)$ satisfying both matrix identities (`transpose_mul_self_regOrthMatrix`,
     `mul_transpose_regOrthMatrix`) and the Bhowmik–King density formula
     (`LinearRegressionDensity.lean`).

9. **Minor typographical slips not affecting formalized statements (`main.tex`)**:
   `prop:composite_invariant_grow` (Section 3.3) prints $\mathbf{\Pi}_1^\delta \mathbf{P}_\delta^{M_n}$
   for $\mathbf{\Pi}_0^\delta \mathbf{P}_\delta^{M_n}$; Section 5.2 prints $\{\mathbf{P}_g^*\}$ twice
   instead of $\{\mathbf{Q}_g^*\}$; and the proof of `lem:prior_sequence_existence` (Section 6.2)
   prints $\rho\{J_l\}/\rho\{J_l K_i L_i\} \to 0$ instead of $\to 1$.
