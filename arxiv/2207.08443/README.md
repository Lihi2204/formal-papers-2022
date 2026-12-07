# Growth Rate of Eventually Positive Kreiss Bounded $C_0$-Semigroups on $L^p$ and $\mathcal{C}(K)$ (`arXiv:2207.08443`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Loris Arnold and Clément Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, Journal of Evolution Equations (2022).

## Formalization Notes

None. All compiled mathematical definitions, propositions, lemmas, remarks, counterexamples, and main theorems of `main.tex` (`arXiv:2207.08443`) are formalized as stated without requiring formalization notes.

## Source & Attribution

- **Title**: *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*
- **Author(s)**: L. Arnold, C. Coine
- **Copyright**: Copyright © 2022 L. Arnold, C. Coine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08443 (`arXiv:2207.08443v2`); DOI: https://doi.org/10.1007/s00028-022-00860-0; Journal of Evolution Equations (Rank #172)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, remarks, counterexamples, and main theorems of `main.tex` (`arXiv:2207.08443`) are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

In `main.tex`, semigroups are written $(T_t)_{t \ge 0}$ with generator $-A$ so that Kreiss and Abel bounds are stated at $R(-\lambda, A)$ for $\mathrm{Re}(\lambda) > 0$. In `Defs.lean`, `IsKreissBounded` and `IsAbelBounded` are phrased equivalently via the semigroup's canonical generator $B = -A$ (`S.complexGenerator hS`), and `isKreissBounded_iff_neg_generator` / `isAbelBounded_iff_neg_generator` establish the exact equivalence with the $-A$ convention.

## Module Structure

- `Papers/arxiv_2207_08443.lean`: Umbrella entry module re-exporting the entire formalization.
- `Papers/arxiv_2207_08443/Defs.lean`: Continuous and discrete Kreiss/Abel/Cesàro/$\alpha$-Kreiss boundedness notions (`Definition 2.1`, `Remark 3.6`), positivity/eventual positivity predicates on Banach lattice complexifications, real Banach lattices, `Lp ℂ p μ`, and `C(K, ℂ)`, and similarity invariance.
- `Papers/arxiv_2207_08443/KreissCharacterizations.lean`: Uniform Kreiss characterization (`Proposition 2.3`), strong Cesàro characterization (`Proposition 2.4`), `Remark 2.5`, and uniform Kreiss implies Kreiss boundedness (`Proposition 2.2`).
- `Papers/arxiv_2207_08443/ResolventIntegral.lean`: Resolvent-to-Cesàro and shifted integral bounds via the Landau–Pringsheim theorem.
- `Papers/arxiv_2207_08443/KreissCesaro.lean`: Five-way equivalence of Kreiss and Cesàro notions under individual eventual positivity (`Proposition 2.6`), discrete equivalence, `Lp` variants, and the 2-dimensional counterexample (`Remark 2.7`).
- `Papers/arxiv_2207_08443/LpOrbitIntegral.lean`: $L^p$-orbit integral and discrete orbit-sum bounds (`Proposition 3.2`, `Remark 3.3`, and the discrete Section 3 bound).
- `Papers/arxiv_2207_08443/LpGrowth.lean`: Dyadic duality interpolation (`Lemma 3.4`, `Remark 3.5`) and `Theorem 3.1` ($\|T_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/p'\}})$).
- `Papers/arxiv_2207_08443/LpDiscreteGrowth.lean`: $\alpha$-Kreiss boundedness on $L^p$ (`Remark 3.6`) and the discrete $L^p$ growth theorem (`Theorem 3.7`).
- `Papers/arxiv_2207_08443/ALAMGrowth.lean`: General growth estimate (`Lemma 4.2`), polynomial-improvement theorems on complex and real `(AL)`-spaces and $L^1(\mu)$ (`Theorems 4.1`, `4.4`, `Remark 4.5`), and on `(AM)`-spaces and $\mathcal{C}(K)$ (`Theorem 4.6`).
- `Papers/arxiv_2207_08443/WeightedShift.lean`: Sharp weighted-translation semigroup on $L^1(\mathbb{R}_+)$ (`Remark 4.3`) and concrete non-vacuity witnesses on `Lp ℂ 2 volume` and `C(Icc 0 1, ℂ)`.

## Source-to-Lean Correspondence

| Source label / result | `main.tex` lines | Lean declaration(s) in `Papers.arxiv_2207_08443` |
|:--- |:--- |:--- |
| Definition 2.1 | `main.tex:199-224` | `IsKreissBounded`, `IsAbelBounded`, `IsUniformlyKreissBounded`, `IsCesaroBounded`, `IsStronglyCesaroBounded` |
| Proposition 2.2 | `main.tex:229-263` | `IsUniformlyKreissBounded.isKreissBounded` |
| Proposition 2.3 | `main.tex:265-312` | `isUniformlyKreissBounded_iff_phase_cesaro` |
| Proposition 2.4 | `main.tex:314-338` | `isStronglyCesaroBounded_iff_circle_average` |
| Remark 2.5 | `main.tex:340-345` | `IsStronglyCesaroBounded.isUniformlyKreissBounded`, `IsStronglyCesaroBounded.isCesaroBounded` |
| Proposition 2.6 | `main.tex:350-379` | `individuallyEventuallyPositive_kreiss_cesaro_tfae`, `lpIndividuallyEventuallyPositive_kreiss_cesaro_tfae` |
| Remark 2.7 (`2×2` counterexample) | `main.tex:382-392` | `exists_cesaroBounded_not_kreissBounded_fin2`, `exists_cesaroBounded_not_kreissBounded_complexification_fin2` |
| Theorem 3.1 | `main.tex:413-417, 523-525` | `maintheorem_lp_growth`, `maintheorem_lp_growth_of_cesaroBounded`, `maintheorem_lp_growth_of_positive` |
| Proposition 3.2 | `main.tex:421-457` | `integral_norm_rpow_le_of_lp_cesaroBounded`, `integral_norm_rpow_le_of_lp_integral_bound` |
| Remark 3.3 ($p = 1$ orbit integral) | `main.tex:460-465` | `integral_norm_le_of_l1_positive_cesaroBounded`, `integral_norm_le_of_l1_cesaroBounded` |
| Lemma 3.4 | `main.tex:469-508` | `norm_semigroup_isBigO_div_log_rpow` |
| Remark 3.5 | `main.tex:510-516` | `norm_semigroup_isBigO_t_div_log_max` |
| Remark 3.6 | `main.tex:527-540` | `isAlphaKreissBounded_one_iff`, `isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one`, `norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one` |
| Discrete equivalence (Section 3) | `main.tex:543-548` | `isDiscreteKreissBounded_iff_isDiscreteCesaroBounded`, `isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp`, `sum_norm_rpow_le_of_lp_discreteCesaroBounded` |
| Theorem 3.7 | `main.tex:549-553` | `maintheorem_lp_discrete_growth`, `maintheorem_lp_discrete_growth_of_kreissBounded` |
| Theorem 4.1 | `main.tex:607-614, 658-678` | `maintheorem_al_growth`, `maintheorem_al_growth_of_cesaroBounded`, `maintheorem_l1_growth` |
| Lemma 4.2 | `main.tex:618-656` | `norm_semigroup_isBigO_mul_exp_neg_integral` |
| Remark 4.3 ($L^1(\mathbb{R}_+)$ shift) | `main.tex:681-683` | `exists_weighted_translation_kreiss_l1_growth` |
| Theorem 4.4 | `main.tex:688-694` | `maintheorem_al_discrete_growth`, `maintheorem_al_discrete_growth_of_cesaroBounded`, `maintheorem_l1_discrete_growth` |
| Remark 4.5 | `main.tex:697-702` | `real_al_growth_of_cesaroBounded`, `real_al_discrete_growth_of_cesaroBounded` |
| Theorem 4.6 | `main.tex:710-752` | `maintheorem_am_growth`, `maintheorem_am_growth_of_cesaroBounded`, `maintheorem_continuousMap_growth` |
| Question 3.8 (`\begin{q}`) | `main.tex:561-569` | Open problems (whether `Theorem 3.1` holds under individual eventual positivity or improves to $O(t^{1-\varepsilon})$); intentionally not formalized |

## Reusable PaperLib Modules

- `PaperLib/Analysis/Normed/BanachLattice/Complexification.lean`: Complexification of real Banach lattices, positive cone spanning, real-part/modulus bridges, `(AL)`/`(AM)`-norm duality (`(AM)` dual is `(AL)`), and canonical `Lp ℂ p μ` / `C(K, ℂ)` order bridges.
- `PaperLib/Analysis/LaplaceTransform/LandauPringsheim.lean`: Landau–Pringsheim abscissa-of-convergence theorems for Laplace integrals and power series.
- `PaperLib/Analysis/Semigroups/ComplexDual.lean`: Complex dual $C_0$-semigroup and full complex-resolvent duality on reflexive complex Banach spaces.
