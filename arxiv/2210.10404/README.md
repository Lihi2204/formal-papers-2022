# On the Gain of Entrainment in the $n$-Dimensional Ribosome Flow Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot**,
*"On the gain of entrainment in the $n$-dimensional ribosome flow model"*, `arXiv:2210.10404v2`,
*J. R. Soc. Interface* **20** (2023), `DOI: 10.1098/rsif.2022.0763`.

## Source & Attribution

- **Title**: *On the gain of entrainment in the $n$-dimensional ribosome flow model*
- **Author(s)**: Ron Ofir, Thomas Kriecherbauer, Lars Grüne, Michael Margaliot
- **Copyright**: Copyright © 2023 Ron Ofir, Thomas Kriecherbauer, Lars Grüne, Michael Margaliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10404v2 (`arXiv:2210.10404v2`); DOI: https://doi.org/10.1098/rsif.2022.0763; J. R. Soc. Interface 20 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, lemmas, propositions, theorems, and corollaries are formalized in Lean 4
  inside `namespace Papers.arxiv_2210_10404` and proved under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical simulation boundary**: All analytical results in Sections 1–3 (`Example 1`,
  `Theorem 1`, `Propositions 2–4`, `Remark 1`, `Corollaries 5–6`, `Definition 1`, exact averaged
  equilibrium and rational bounds for `Examples 2–3`, and analytical period averages and
  non-degeneracy of the cosine-modulated periodic rates in `Example 4`) are formally proved.
  Time-domain ODE integration plots and floating-point simulation trajectories (`Figures 1–4` and
  `Table 1`) are numerical illustrations in the source paper and are not simulated numerically in
  Lean.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2210.10404/Defs.lean` | $n$-dimensional RFM vector field, explicit $n = 1, 3$ forms, clamped global Lipschitz extension, and existence/uniqueness of the interior constant-rate equilibrium. |
| `Papers/arxiv-2210.10404/ScalarTanhExample.lean` | Scalar contractive control system $\dot x = 1 - \frac{3}{2}\tanh(x) + u(t)$ (`Example 1`), unique attracting $1$-periodic solution for $u(t) = \sin(2\pi t)$, and analytic proof of strict gain of entrainment $\int_0^1 \gamma(t)\,dt > \frac{1}{2}\log 5$. |
| `Papers/arxiv-2210.10404/Entrainment.lean` | Forward invariance of $[0, 1]^n$, $\ell^1$ non-expansiveness, existence and uniqueness of the interior $T$-periodic RFM solution $\gamma(t) \in (0, 1)^n$, production rates $R_C$ and $R_P$, and the Gain of Entrainment predicate. |
| `Papers/arxiv-2210.10404/Moments.lean` | Shifted coordinates $z_i(t) = \gamma_i(t) - e_i$, second- and third-order periodic moments $\eta_{i,j}$ and $\eta_{i,j,k}$, compartmental conservation (`Proposition 2`, `Remark 1`), third-order moment reduction (`Proposition 3`), quadratic dissipation lower bounds (`Proposition 4`), and 1D RFM no-GOE with equality characterization (`Corollary 5`). |
| `Papers/arxiv-2210.10404/Witnesses.lean` | Degenerate vs. non-degenerate periodic solutions (`Definition 1`), general boundary-modulated non-degeneracy criteria, concrete 3D periodic RFM analysis (`Examples 2–3`), and cosine-modulated periodic rate families (`Example 4`). |
| `Papers/arxiv-2210.10404/MainResults.lean` | Sufficient conditions `(I)`–`(VI)` and no-GOE (`Theorem 1`), strict inequality $R_P < R_C$ for non-degenerate periodic solutions (`Corollary 6`), and concrete non-degenerate instantiations. |

## Formalized Results

- **Scalar contractive example (`Example 1`)**:
  `tanhExampleField`, `tanhExampleControl`, `tanhExampleEquilibrium`,
  `existsUnique_tanhExamplePeriodicSol`, `tanhExamplePeriodicSol`, `tanhExamplePeriodicSol_ges`,
  `tanhExample_strict_goe`.
- **RFM dynamics, equilibrium, and entrainment**:
  `rfmField`, `rfmField_dim1`, `rfmField_dim3`, `IsRFMEquilibrium`,
  `existsUnique_isRFMEquilibrium`, `rfmEquilibrium`, `existsUnique_rfmPeriodicSol`,
  `rfmPeriodicSol`, `rfmConstantProductionRate`, `rfmPeriodicProductionRate`,
  `HasRFMGainOfEntrainment`.
- **Examples 2–3 (3D $2\pi$-periodic RFM)**:
  `rfmExampleDim3Rates`, `existsUnique_rfmExampleDim3PeriodicSol`,
  `rfmRateAverage_rfmExampleDim3Rates`, `rfmEquilibrium_rfmExampleDim3_last`,
  `rfmConstantProductionRate_rfmExampleDim3`, `rfmEquilibrium_rfmExampleDim3_last_bounds`,
  `rfmConstantProductionRate_rfmExampleDim3_bounds`.
- **Proposition 2 & Remark 1 (moment conservation and production-rate identity)**:
  `rfmMoment2_zero_one_eq_neg_last`, `rfmPeriodicProductionRate_eq_sub_rfmMoment2`,
  `not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg`,
  `rfmPeriodicProductionRate_lt_of_rfmMoment2_pos`,
  `exists_mem_Ico_u_zero_shifted_eq_neg_u_last_shifted`.
- **Proposition 3 (third-order moment reduction)**: `rfmMoment3_eq`.
- **Proposition 4 (quadratic dissipation lower bounds)**:
  `rfmMoment2_zero_one_sub_eq_quad`, `rfmMoment2_zero_one_ge`, `rfmMoment2_zero_one_eq_iff`,
  `rfmMoment2_zero_one_ge_first`, `rfmMoment2_zero_one_ge_last`,
  `not_hasRFMGainOfEntrainment_of_rfmMoment2_one_two_nonneg`,
  `not_hasRFMGainOfEntrainment_of_rfmMoment2_penult_nonpos`.
- **Corollary 5 (1D no-GOE and proportionality characterization)**:
  `rfm_dim1_not_hasGainOfEntrainment`, `rfm_dim1_periodicProductionRate_le`,
  `rfm_dim1_periodicProductionRate_eq_iff`.
- **Theorem 1 (cases `(I)`–`(VI)`)**:
  `SatisfiesRFMNoGOEConditionI`–`SatisfiesRFMNoGOEConditionVI`, `SatisfiesRFMNoGOECondition`,
  `rfm_no_goe_caseI`–`rfm_no_goe_caseVI`, `rfm_no_goe_of_main_conditions`.
- **Definition 1 (degenerate vs. non-degenerate periodic solutions)**:
  `IsRFMDegenerateSol`, `IsRFMNonDegenerateSol`, `isRFMNonDegenerateSol_of_const_tail`,
  `isRFMNonDegenerateSol_of_const_init`.
- **Corollary 6 (strict loss of entrainment $R_P < R_C$ for non-degenerate solutions)**:
  `rfm_strict_loe_caseI`–`rfm_strict_loe_caseVI`, `rfm_strict_loe_of_main_conditions`.
- **Example 4 (cosine-modulated periodic rates) & non-degenerate instantiations**:
  `rfmCosineRate`, `periodAverage_rfmCosineRate`, `rfmCosineRate_not_const`,
  `isRFMNonDegenerateSol_rfmCosineRate_zero`, `isRFMNonDegenerateSol_rfmCosineRate_last`,
  `rfmCosineRate_init_strict_loe`, `rfmCosineRate_exit_strict_loe`.
