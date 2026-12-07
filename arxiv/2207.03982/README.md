# Approximation by Simple Poles -- Part I (`arXiv:2207.03982v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael W. Fisher, Gabriela Hug, and Florian Dörfler, *"Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in Hardy Space"*, `arXiv:2207.03982v1` (`part1_v2.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Michael W. Fisher, Gabriela Hug, and Florian Dörfler, *"Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in Hardy Space"*, `arXiv:2207.03982v1` (`part1_v2.tex`).

All main theorems (Theorems 1–4 and Corollary 1) hold as stated in `arXiv:2207.03982v1`. Two supporting statements in Section 4 require minor hypothesis or limit-notation clarifications when formalized:

1. **Pairwise distinctness of $p_1, \dots, p_m$ in Lemma 3 (Section 4.1, `part1_v2.tex:1536-1552`) and Corollary 2 (Section 4.1, `part1_v2.tex:1722-1743`)**:
   - **Source statement**: Lemma 3 and Corollary 2 quantify over arbitrary $p_1, \dots, p_m \in \mathbb{D}$ (respectively $p_1, \dots, p_m \in \overline{B}_r$ with $r \in (0, 1)$ and $\hat{d}(q) = \max_i |p_i - q| < 1$) without assuming that $p_1, \dots, p_m$ are pairwise distinct, and Lemma 3 places $z \in \partial\mathbb{D}$ before the existential quantifier on $c_1, \dots, c_m$ whereas Corollary 2 (`part1_v2.tex:1803-1818`) applies the same constants uniformly across all $z \in \partial\mathbb{D}$.
   - **Proof dependency and counterexample**: The proof of Lemma 3 (Eq. (5), `part1_v2.tex:1565`) defines $c_i = \prod_{j \ne i} (p_i - p_j)^{-1}$, which requires $p_i \ne p_j$ for $i \ne j$. Without pairwise distinctness, setting $m = 2$, $r = 1 / 2 \in (0, 1)$, $p_1 = p_2 = 0 \in \overline{B}_{1/2}$, and $q = 0 \in \mathbb{D}$ satisfies all stated hypotheses with $\hat{d}(0) = 0 < 1$ and right-hand side $0$, while for every $c_1, c_2 \in \mathbb{C}$ the difference $(c_1 + c_2) z^{-1} - z^{-2}$ has both $\mathcal{H}_2$ norm and $\mathcal{H}_\infty$ norm at least $1$ (`Papers.arxiv_2207_03982.counterexample_siso_nonDistinct_poles` in `Papers/arxiv-2207.03982/Examples.lean`).
   - **Formalized statement**: `Papers.arxiv_2207_03982.exists_simplePole_pointwise_bound` and `Papers.arxiv_2207_03982.exists_siso_simplePole_hardy_bound` in `Papers/arxiv-2207.03982/SimplePoleApprox.lean` include the hypothesis `Function.Injective p` and establish the bound uniformly over $z \in \partial\mathbb{D}$. Theorem 1 (Section 3.1) is unaffected because each $\mathcal{P}(q, j) \subseteq \mathcal{P}$ is a finite set of $j$ distinct poles.

2. **Asymptotic limit notation in Corollary 4 (Section 4.3, `part1_v2.tex:2682`)**:
   - **Source statement**: The second display of Corollary 4 (`part1_v2.tex:2682`) writes $\lim_{m \to \infty} \lim_{k \to m - 1} d(p_k, p_{k+1}) = 2\pi c_m$, where $p_k = p_k^{(m)}$ (Eq. (2), `part1_v2.tex:1010-1017`) is parameterized by $m$ for $k \in \{1, \dots, m / 2\}$ and $m$ appears both as the bound variable of $\lim_{m \to \infty}$ on the left-hand side and free in $2\pi c_m > 0$ on the right-hand side. Along the outermost spiral pole pair $(p_{n-1}^{(2n)}, p_n^{(2n)})$ (`m = 2n`), the unnormalized distance $d(p_{n-1}^{(2n)}, p_n^{(2n)})$ converges to $0$ as $n \to \infty$ (`Papers.arxiv_2207_03982.tendsto_dist_spiralPole_outermost_zero`), so it does not converge to $2\pi c_{m_0} > 0$ for any fixed $m_0$ (`Papers.arxiv_2207_03982.counterexample_outermost_spiralPole_unnormalized` in `Papers/arxiv-2207.03982/Examples.lean`).
   - **Formalized statements**: `Papers/arxiv-2207.03982/SpiralCovering.lean` proves both asymptotic statements justified by Lemma 5 (Section 4.3, `part1_v2.tex:2529-2540`): for fixed $m$, $\lim_{k \to \infty} d(p_{k+1}^{(m)}, p_{k+2}^{(m)}) = 2\pi c_m$ (`Papers.arxiv_2207_03982.tendsto_dist_spiralPole_atTop`), and for growing $m = 2n$, $\lim_{n \to \infty} \frac{d(p_{n-1}^{(2n)}, p_n^{(2n)})}{2\pi c_{2n}} = 1$ (`Papers.arxiv_2207_03982.tendsto_dist_spiralPole_outermost_div`). Corollary 5 and Theorem 4 rely only on the strict upper bound $d(p_k, p_{k+1}) < 2\pi c_m$ (`Papers.arxiv_2207_03982.dist_spiralPole_lt`), which holds as stated.

## Source & Attribution

- **Title**: *Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in Hardy Space*
- **Author(s)**: Michael W. Fisher, Gabriela Hug, Florian Dörfler
- **Copyright**: Copyright © 2022 Michael W. Fisher, Gabriela Hug, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03982 (`arXiv:2207.03982v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2207_03982`, built on canonical shared carriers for unit-disk Hardy spaces, polynomial stability, matrix spectral/Frobenius norms, Kuratowski/Hausdorff hyperspace convergence, and partial fraction decompositions. Every formalization proof uses only standard Lean axioms.

The formalization covers all definitions, Assumptions A1–A5, uniform closed-ball truncation with plant-pole separation, and all 14 core compiled results of `arXiv:2207.03982v1`:

| Source result (`part1_v2.tex`) | Lean declaration(s) (`Papers.arxiv_2207_03982.*`) | Module |
|:--- |:--- |:--- |
| Lemma 1 (Section 3.2) | `IsSpaceFilling.exhibitsGeometricConvergence`, `ExhibitsGeometricConvergence.isSpaceFilling`, `isSpaceFilling_iff_exhibitsGeometricConvergence` | [PoleConvergence.lean](Papers/arxiv_2207_03982/PoleConvergence.lean) |
| Lemma 2 (Section 4.1) | `norm_pow_sub_prod_le_sum_powersetCard` | [SimplePoleApprox.lean](Papers/arxiv_2207_03982/SimplePoleApprox.lean) |
| Lemma 3 (Section 4.1) | `norm_sum_lagrangePoleCoeff_sub_inv_pow_le`, `exists_simplePole_pointwise_bound` | [SimplePoleApprox.lean](Papers/arxiv_2207_03982/SimplePoleApprox.lean) |
| Corollary 2 (Section 4.1) | `exists_siso_simplePole_hardy_bound`, `scalarHardyHInfNorm_lagrangePoleCoeff_sub_le` | [SimplePoleApprox.lean](Papers/arxiv_2207_03982/SimplePoleApprox.lean) |
| Theorem 1 (Section 3.1) | `exists_simplePoleApprox_of_polesInClosedBall`, `exists_mem_simplePoleApproxSpace_of_polesInClosedBall`, `exists_simplePoleApprox` | [SimplePoleApprox.lean](Papers/arxiv_2207_03982/SimplePoleApprox.lean) |
| Theorem 2 (Section 3.2) | `tendstoSetKuratowski_simplePoleApproxSpace_h2`, `tendstoSetKuratowski_simplePoleApproxSpace_hInf`, `tendstoSetKuratowski_simplePoleApproxSpace` | [Density.lean](Papers/arxiv_2207_03982/Density.lean) |
| Theorem 3 (Section 3.2) | `exists_simplePole_convergenceRate`, `exists_mem_simplePoleApproxSpace_convergenceRate` | [Density.lean](Papers/arxiv_2207_03982/Density.lean) |
| Lemma 4 (Section 4.3) | `dist_spiralPoint_add_two_pi` | [SpiralGeometry.lean](Papers/arxiv_2207_03982/SpiralGeometry.lean) |
| Corollary 3 (Section 4.3) | `exists_spiralPoint_dist_lt` | [SpiralGeometry.lean](Papers/arxiv_2207_03982/SpiralGeometry.lean) |
| Lemma 5 (Section 4.3) | `strictMonoOn_spiralPairDistSq`, `spiralPairDistSq_lt`, `tendsto_spiralPairDistSq_atTop` | [SpiralGeometry.lean](Papers/arxiv_2207_03982/SpiralGeometry.lean) |
| Corollary 4 (Section 4.3) | `dist_spiralPole_lt`, `tendsto_dist_spiralPole_atTop`, `tendsto_dist_spiralPole_outermost_div`, `tendsto_dist_spiralPole_outermost_zero` | [SpiralCovering.lean](Papers/arxiv_2207_03982/SpiralCovering.lean) |
| Corollary 5 (Section 4.3) | `exists_spiralPole_dist_lt`, `exists_subset_spiralPoleSet_card_dist_lt` | [SpiralCovering.lean](Papers/arxiv_2207_03982/SpiralCovering.lean) |
| Theorem 4 (Section 3.3) | `poleMaxDist_spiralPoleSet_le`, `geometricConvergenceRate_spiralPoleSeq`, `isSpaceFilling_spiralPoleSeq`, `tendsto_hausdorffDist_spiralPoleSet` | [PoleConvergence.lean](Papers/arxiv_2207_03982/PoleConvergence.lean) |
| Corollary 1 (Section 3.3) | `exists_spiral_simplePole_convergenceRate`, `exists_mem_simplePoleApproxSpace_spiral_convergenceRate` | [Density.lean](Papers/arxiv_2207_03982/Density.lean) |

## Source Notes

All main theorems (Theorems 1–4 and Corollary 1) hold as stated in `arXiv:2207.03982v1`. Two supporting statements in Sections 4.1 and 4.3 require minor formal clarifications documented with compiling counterexamples and exact formalizations in `## Formalization Notes`:

1. Pairwise distinctness (`Function.Injective p`) in Lemma 3 and Corollary 2 (Section 4.1), where Eq. (5) divides by $\prod_{j \neq i}(p_i - p_j)$ (`counterexample_siso_nonDistinct_poles` in [Examples.lean](Papers/arxiv_2207_03982/Examples.lean)).
2. Asymptotic limit indexing in the second display of Corollary 4 (Section 4.3), distinguishing the fixed-$m$ limit $\lim_{k \to \infty} d(p_k^{(m)}, p_{k+1}^{(m)}) = 2\pi c_m$ and normalized outermost limit $\lim_{n \to \infty} d(p_{n-1}^{(2n)}, p_n^{(2n)}) / (2\pi c_{2n}) = 1$ from the unnormalized constant-target limit (`counterexample_outermost_spiralPole_unnormalized` in [Examples.lean](Papers/arxiv_2207_03982/Examples.lean)).

## Module Inventory

- [Papers/arxiv-2207.03982.lean](Papers/arxiv_2207_03982/): top-level umbrella importing all 10 submodules.
- [TransferFunction.lean](Papers/arxiv_2207_03982/TransferFunction.lean): `ProperTransferFun` ($\mathcal{R}\mathcal{H}_\infty$), `StrictlyProperTransferFun` ($\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$), complex pole sets, unit-circle infimal distance, and spectral/Frobenius matrix norm bounds.
- [HardyNorms.lean](Papers/arxiv_2207_03982/HardyNorms.lean): scalar and matrix $\mathcal{H}_\infty$/$\mathcal{H}_2$ norms, exterior-disk Hardy membership, norm definiteness, and metric space structures `hInfMetricSpace` and `h2MetricSpace`.
- [PartialFraction.lean](Papers/arxiv_2207_03982/PartialFraction.lean): pole multiplicities, canonical partial fraction residues `pfdCoeff`, evaluation identity `eval_eq_pfd`, and conjugation-closed simple-pole transfer function synthesis `simplePoleTransferFun`.
- [SpiralGeometry.lean](Papers/arxiv_2207_03982/SpiralGeometry.lean): Archimedes spiral parametrization, injectivity via irrationality of $\pi$, winding spacing, and analytic monotonicity of consecutive squared pole distances.
- [SpiralCovering.lean](Papers/arxiv_2207_03982/SpiralCovering.lean): spiral pole distance bounds and asymptotics, unit-disk covering, and finite selections `spiralPoleSet n`.
- [PoleSelection.lean](Papers/arxiv_2207_03982/PoleSelection.lean): Kuratowski set convergence, closest-pole subsets `closestPoles`, worst-case geometric error `poleMaxDist`, Assumptions A1–A5, plant separation margin `plantSeparationDelta`, space-filling and geometric convergence rates, and `simplePoleApproxSpace`.
- [SimplePoleApprox.lean](Papers/arxiv_2207_03982/SimplePoleApprox.lean): subset expansion (Lemma 2), Lagrange partial fractions, SISO bounds (Lemma 3, Corollary 2), and MIMO simple-pole approximation (Theorem 1).
- [PoleConvergence.lean](Papers/arxiv_2207_03982/PoleConvergence.lean): compact metric equivalence of Kuratowski and Hausdorff convergence, Lemma 1, uniform closed-ball truncation with plant separation, and spiral convergence rate (Theorem 4).
- [Density.lean](Papers/arxiv_2207_03982/Density.lean): Kuratowski density in $\mathcal{H}_2$ and $\mathcal{H}_\infty$ (Theorem 2), uniform geometric convergence rate (Theorem 3), and $1/n^{1/2}$ spiral rate (Corollary 1).
- [Examples.lean](Papers/arxiv_2207_03982/Examples.lean): compiling formalization notes counterexamples and the non-degenerate $2 \times 2$ MIMO witness `benchmarkMIMO` jointly satisfying `PolesInClosedBall` and Assumptions A1–A5 (`benchmarkMIMO_joint_assumptions`).
