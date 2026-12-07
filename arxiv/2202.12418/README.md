# On the Role of the Point at Infinity in Deny's Principle of Positivity of Mass for Riesz Potentials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Natalia Zorii's paper *"On the role of the point at infinity in Deny's principle of positivity of mass for Riesz potentials"* (`arXiv:2202.12418v2`).

## Source & Attribution

- **Title**: *On the role of the point at infinity in Deny's principle of positivity of mass for Riesz potentials*
- **Author(s)**: Natalia Zorii
- **Copyright**: Copyright © 2022 Natalia Zorii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12418 (`arXiv:2202.12418v2`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

For $n \in \mathbb{N}$ and $\alpha \in (0, 2]$ with $\alpha < n$, let $\kappa_\alpha(x, y) = |x - y|^{\alpha - n}$ be the Riesz kernel on $\mathbb{R}^n$, $\mathfrak{M}^+$ the cone of positive Radon measures $\mu$ whose Riesz potential $\kappa_\alpha \mu(x) = \int |x - y|^{\alpha - n}\,d\mu(y)$ is not identically $\infty$, and $c_\alpha(A)$ the inner $\alpha$-Riesz capacity of $A \subseteq \mathbb{R}^n$.

The formalization establishes all results and proofs of `arXiv:2202.12418v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms:

- **Deny's Principle of Positivity of Mass (`Theorem 1.1`)**: If $\mu, \nu \in \mathfrak{M}^+$ satisfy $\kappa_\alpha \mu \le \kappa_\alpha \nu$ everywhere (or nearly everywhere) on $\mathbb{R}^n$, then $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$.
- **Strengthened Positivity of Mass (`Theorem 1.2`)**: For an arbitrary set $A \subseteq \mathbb{R}^n$ that is **not** inner $\alpha$-thin at infinity, if $\mu, \nu \in \mathfrak{M}^+$ satisfy $\kappa_\alpha \mu \le \kappa_\alpha \nu$ nearly everywhere on $A$, then $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$.
- **Sharpness (`Theorem 1.4`)**: Conversely, if $A \subseteq \mathbb{R}^n$ **is** inner $\alpha$-thin at infinity, then there exist $\mu_0, \nu_0 \in \mathfrak{M}^+$ such that $\kappa_\alpha \mu_0 = \kappa_\alpha \nu_0$ nearly everywhere on $A$, yet $\nu_0(\mathbb{R}^n) < \mu_0(\mathbb{R}^n)$ (witnessed by choosing $\mu_0 \in \mathfrak{M}^+$ with $\mu_0^A(\mathbb{R}^n) < \mu_0(\mathbb{R}^n)$ via `Theorem 4.2(iii)` and setting $\nu_0 = \mu_0^A$).
- **Capacity-Null & Regular-Point Extensions (`Theorem 1.5`, `Remark 1.6`, `Remark 3.7`)**: For arbitrary $A \subseteq \mathbb{R}^n$ and $c_\alpha$-absolutely continuous $\mu, \nu \in \mathfrak{M}^+_A$ (or any $\mu, \nu \in \mathfrak{M}^+_A$ when $A \cap A_I = \varnothing$), $\kappa_\alpha \mu \le \kappa_\alpha \nu$ n.e. on $A$ implies $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$; furthermore, closed proper subsets not inner $\alpha$-thin at infinity exhibit infinitely many minimum-mass measures in $\Gamma_{A, \mu}$.
- **Signed-Measure Corollaries (`Corollary 1.7`, `Corollary 1.8`)**: If $\xi \in \mathfrak{M}$ satisfies $\xi^+(\mathbb{R}^n) > \xi^-(\mathbb{R}^n)$, then $\kappa_\alpha \xi > 0$ outside a subset that is inner $\alpha$-thin at infinity; if $\xi^+(\mathbb{R}^n) \ne \xi^-(\mathbb{R}^n)$, then $\{x \in \mathbb{R}^n : \kappa_\alpha \xi(x) = 0\}$ is inner $\alpha$-thin at infinity.
- **Potential-Theoretic Infrastructure (`Sections 2–4`)**: Pre-Hilbert space $\mathcal{E}_\alpha$, Deny–Cartan strong completeness of $\mathcal{E}_\alpha^+$, inner capacity $c_\alpha(A)$, monotone net convergence (`Theorem 2.1`), complete maximum / domination / Frostman maximum principles (`Theorem 2.2`), strengthened countable Borel subadditivity (`Lemma 3.1`), inner $\alpha$-Riesz balayage onto arbitrary sets (`Definition 3.2`, `Theorem 3.3`), minimum total mass (`Corollary 3.6`, `Remark 3.7`), reciprocity (`Corollary 3.8`), compact exhaustion convergence (`Theorem 3.10`), inner $\alpha$-harmonic measure, Wiener's criterion (Eq. (3.11)), Kellogg–Evans-type theorem (Eq. (3.12)), inner equilibrium measures (`Definition 4.1`), sphere inversion and Kelvin transform, five-way characterization of inner $\alpha$-thinness at infinity (`Theorem 4.2`, `Definition 4.3`), three-way characterization of finite capacity (`Theorem 4.5`), capacity vs. thinness (`Corollary 4.6`), and equilibrium measure regularity and compact exhaustion (`Theorem 4.8`).
- **Explicit Horn Examples (`Example 1.9`, `Example 4.7`, `Corollary 4.6(b)`)**: In $\mathbb{R}^3$ for $\alpha = 2$, the algebraic horn $F_1 = \{x_1 \ge 0,\, x_2^2 + x_3^2 \le x_1^{-2s}\}$ ($s \ge 0$) is not inner $2$-thin at infinity, whereas the exponential horn $F_2 = \{x_1 \ge 0,\, x_2^2 + x_3^2 \le \exp(-2 x_1^s)\}$ ($s > 0$) is inner $2$-thin at infinity and satisfies $c_2(F_2) < \infty \iff s > 1$.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2202.12418v2`) | Lean 4 Declaration(s) in `Papers.arxiv_2202_12418` | Module |
| --- | --- | --- |
| `Theorem 1.1` (Eq. (1.2)) | `measure_univ_le_of_rieszPotential_le_of_isRieszAdmissible`, `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn`, `measure_univ_le_of_rieszPotential_le`, `measure_univ_le_of_rieszPotential_le_ae` | `PositivityOfMass`, `RieszMeasures` |
| `Theorem 1.2` | `measure_univ_le_of_not_isInnerRieszThinAtInfinity` | `PositivityOfMass` |
| `Theorem 1.4` | `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity` | `PositivityOfMass` |
| `Theorem 1.5` | `measure_univ_le_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn` | `PositivityOfMass` |
| `Remark 1.6` | `measure_univ_le_of_disjoint_innerRieszIrregularPoints_of_isConcentratedOn` | `PositivityOfMass` |
| `Corollary 1.7` | `isInnerRieszThinAtInfinity_rieszPotential_not_pos` | `PositivityOfMass` |
| `Corollary 1.8` | `isInnerRieszThinAtInfinity_rieszPotential_eq` | `PositivityOfMass` |
| `Example 1.9` (Eqs. (1.3)–(1.4)) | `hornSet`, `algebraicHornSet`, `exponentialHornSet`, `not_isInnerRieszThinAtInfinity_algebraicHornSet`, `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn_algebraicHornSet`, `isInnerRieszThinAtInfinity_exponentialHornSet`, `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_exponentialHornSet` | `HornExamples` |
| `Section 2` (Pre-Hilbert space $\mathcal{E}_\alpha$, strong completeness, inner capacity Eq. (2.1)) | `IsFiniteRieszEnergy`, `rieszEnergyDistSq_nonneg`, `TendstoStrongly`, `tendstoVaguely_of_tendstoStrongly`, `existsUnique_tendstoStrongly_of_cauchy`, `innerRieszCapacity`, `innerRieszCapacity_eq_iSup_isCompact` | `EnergyPreHilbert`, `DenyCompletenessCapacity`, `InnerRieszCapacity` |
| `Theorem 2.1` | `exists_isRieszAdmissible_tendsto_of_monotone_net` | `ExcessiveMonotone` |
| `Theorem 2.2` | `rieszPotential_ereal_le_add_of_ae_le`, `rieszPotential_le_add_ofReal_of_ae_le`, `rieszPotential_le_add_of_ae_le`, `rieszPotential_le_of_ae_le`, `rieszPotential_le_const_of_ae_le` | `ExcessiveMonotone` |
| `Lemma 3.1` | `innerRieszCapacity_iUnion_inter_borel_le_tsum` | `InnerRieszCapacity` |
| `Definition 3.2` (Eqs. (3.2)–(3.3)) | `balayageSuperharmonicClass_def`, `isInnerRieszBalayage_def`, `innerRieszBalayage` | `InnerBalayage` |
| `Theorem 3.3` (Eqs. (3.4)–(3.6)) | `existsUnique_isInnerRieszBalayage`, `isInnerRieszBalayage_innerRieszBalayage`, `nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq`, `rieszPotential_innerRieszBalayage_le`, `isInnerRieszBalayage_iff_forall_isFiniteRieszEnergy_rieszMutualEnergy_eq`, `tendstoVaguely_innerRieszBalayage_of_monotone_seq`, `tendsto_rieszPotential_innerRieszBalayage_of_monotone_seq` | `InnerBalayage` |
| `Corollary 3.6` (Eq. (3.7)) | `innerRieszBalayage_mem_balayageSuperharmonicClass`, `measure_univ_innerRieszBalayage_le_of_mem` | `InnerBalayage` |
| `Remark 3.7` (Eq. (3.8)) | `innerRieszBalayage_ne_and_measure_univ_eq_of_isClosed_of_not_isInnerRieszThinAtInfinity`, `mem_balayageSuperharmonicClass_and_measure_univ_eq_convex_comb` | `PositivityOfMass` |
| `Corollary 3.8` (Eq. (3.9)) | `rieszMutualEnergy_innerRieszBalayage_comm` | `InnerBalayage` |
| `Theorem 3.10` | `tendstoVaguely_innerRieszBalayage_compact`, `tendsto_rieszPotential_innerRieszBalayage_compact`, `iSup_rieszPotential_innerRieszBalayage_compact`, `tendstoStrongly_innerRieszBalayage_compact` | `InnerBalayage` |
| `Section 3` (Regularity Eq. (3.10), Wiener criterion Eq. (3.11), Kellogg–Evans Eq. (3.12)) | `innerHarmonicMeasure_def`, `mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq`, `not_isInnerRieszRegular_invertedSet_iff_summable`, `measurableSet_innerRieszRegularPoints`, `measurableSet_innerRieszIrregularPoints`, `innerRieszCapacity_inter_innerRieszIrregularPoints_eq_zero` | `InnerRegularity`, `WienerCriterion`, `KelloggEvans`, `EquilibriumThinness` |
| `Definition 4.1` (Eq. (4.1)) | `EquilibriumSuperharmonicClass`, `IsInnerRieszEquilibriumMeasure`, `innerRieszEquilibriumMeasure` | `EquilibriumThinness` |
| `Section 4` (Inversion Eq. (4.2), Kelvin transform Eqs. (4.3)–(4.4)) | `sphereInversion`, `invertedSet`, `kelvinTransform`, `rieszPotential_kelvinTransform_sphereInversion` | `KelvinTransform` |
| `Theorem 4.2` (Eq. (4.5)) & `Definition 4.3` | `thinAtInfinity_tfae`, `kelvinTransform_innerRieszEquilibriumMeasure`, `innerRieszEquilibriumMeasure_eq_kelvinTransform`, `isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure` | `ThinnessAtInfinity`, `EquilibriumThinness` |
| `Theorem 4.5` | `finiteCapacity_tfae` | `ThinnessAtInfinity` |
| `Corollary 4.6(a)–(b)` | `innerRieszCapacity_eq_top_of_not_isInnerRieszThinAtInfinity`, `exists_isInnerRieszThinAtInfinity_and_innerRieszCapacity_eq_top` | `ThinnessAtInfinity`, `HornExamples` |
| `Example 4.7` | `innerRieszCapacity_exponentialHornSet_eq_top`, `innerRieszCapacity_exponentialHornSet_lt_top`, `innerRieszCapacity_exponentialHornSet_lt_top_iff` | `HornExamples` |
| `Theorem 4.8` (Eqs. (4.6)–(4.8)) | `rieszPotential_innerRieszEquilibriumMeasure_eq_one_of_isInnerRieszRegular`, `rieszPotential_le_one_of_isInnerRieszEquilibriumMeasure`, `tendstoVaguely_innerRieszEquilibriumMeasure_compact`, `tendsto_rieszPotential_innerRieszEquilibriumMeasure_compact`, `iSup_rieszPotential_innerRieszEquilibriumMeasure_compact` | `ThinnessAtInfinity`, `EquilibriumThinness` |

## Module Architecture

1. `Papers/arxiv_2202_12418.lean` — Root umbrella importing all 16 leaf modules.
2. `Papers/arxiv_2202_12418/RieszMeasures.lean` — Riesz kernels, potentials, mutual/self energy, signed Radon measures, vague convergence, and classical positivity of mass (`Theorem 1.1`).
3. `Papers/arxiv_2202_12418/EnergyPreHilbert.lean` — Laplace–Gaussian $L^2$ representation of the Riesz kernel and pre-Hilbert structure of $\mathcal{E}_\alpha$ (`Section 2`).
4. `Papers/arxiv_2202_12418/GreenSemigroup.lean` — Isotropic $\alpha$-stable semigroup and superharmonic convolution properties.
5. `Papers/arxiv_2202_12418/ExcessiveMonotone.lean` — Excessive functions, monotone net convergence (`Theorem 2.1`), and the complete maximum, domination, and Frostman maximum principles (`Theorem 2.2`).
6. `Papers/arxiv_2202_12418/DenyCompletenessCapacity.lean` — Strong energy topology, Deny–Cartan completeness of $\mathcal{E}_\alpha^+$, and cone projection onto $\mathcal{E}'_A$ (`Section 2`).
7. `Papers/arxiv_2202_12418/InnerRieszCapacity.lean` — Inner Riesz capacity, compact exhaustion, strengthened countable Borel subadditivity (`Lemma 3.1`), and `n.e.` predicates.
8. `Papers/arxiv_2202_12418/PotentialUniqueness.lean` — Far-field tightness, semigroup test-function approximation, and uniqueness of Riesz potentials.
9. `Papers/arxiv_2202_12418/InnerBalayage.lean` — Inner $\alpha$-Riesz balayage onto arbitrary sets (`Definition 3.2`, `Theorem 3.3`), minimum total mass (`Corollary 3.6`), reciprocity (`Corollary 3.8`), and compact exhaustion (`Theorem 3.10`).
10. `Papers/arxiv_2202_12418/InnerRegularity.lean` — Inner $\alpha$-harmonic measure, inner $\alpha$-regular/irregular points (Eq. (3.10)), and bounded-set equilibrium measures.
11. `Papers/arxiv_2202_12418/KelvinTransform.lean` — Unit-sphere inversion (Eq. (4.2)), Kelvin transformation (Eqs. (4.3)–(4.4)), and Riesz capacity scaling.
12. `Papers/arxiv_2202_12418/WienerCriterion.lean` — Wiener's dyadic series criterion for inner $\alpha$-regularity (Eq. (3.11)).
13. `Papers/arxiv_2202_12418/KelloggEvans.lean` — Borel measurability of $A^r$ and $A_I$, and the Kellogg–Evans-type theorem $c_\alpha(A \cap A_I) = 0$ (Eq. (3.12)).
14. `Papers/arxiv_2202_12418/EquilibriumThinness.lean` — Inner equilibrium measures (`Definition 4.1`), $c_\alpha$-absolute continuity, and Kelvin-transform characterization of thinness at infinity.
15. `Papers/arxiv_2202_12418/ThinnessAtInfinity.lean` — Five-way equivalence for thinness at infinity (`Theorem 4.2`, `Definition 4.3`), three-way equivalence for finite capacity (`Theorem 4.5`), capacity comparison (`Corollary 4.6(a)`), and equilibrium measure exhaustion (`Theorem 4.8`).
16. `Papers/arxiv_2202_12418/PositivityOfMass.lean` — Deny's principle and strengthened positivity of mass (`Theorems 1.1, 1.2, 1.4, 1.5`, `Remarks 1.6, 3.7`, `Corollaries 1.7, 1.8`).
17. `Papers/arxiv_2202_12418/HornExamples.lean` — Algebraic and exponential horns in $\mathbb{R}^3$ (`Examples 1.9, 4.7`) and general-dimension thin sets of infinite capacity (`Corollary 4.6(b)`).
