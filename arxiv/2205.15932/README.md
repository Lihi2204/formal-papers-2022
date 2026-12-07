# Parking on the Infinite Binary Tree (`arXiv:2205.15932v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David Aldous, Alice Contat, Nicolas Curien, and Olivier Hénard,
*"Parking on the infinite binary tree"*, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled text of `ParkingBinary.tex`
(`arXiv:2205.15932v2`, before `\end{document}`).

### 1. Missing `μ_0` Factors in the `[x^2]` Coefficients of `F(x, y)` (Section 3.1)

- **Source location**: `ParkingBinary.tex`, Section 3.1 (*Fully parked trees*, line 649).
- **Note**: In the displayed expansion of the bivariate generating series `F(x, y)`, the
  coefficients of `x^2 y^0` and `x^2 y^1` are printed as `2(\mu_2 + \mu_1^2)` and
  `2y(\mu_3 + 2\mu_1\mu_2)`. For a two-vertex fully parked tree with `2` or `3` cars arriving at
  the non-root vertex and `0` cars arriving at the root, the tree weight carries a `\mu_0` factor
  (`μ_2 μ_0` and `μ_3 μ_0`), so the exact coefficients are `2(\mu_2 \mu_0 + \mu_1^2)` and
  `2(\mu_3 \mu_0 + 2\mu_1\mu_2)`.
- **Counterexamples**:
  - `Papers.arxiv_2205_15932.fptCoeff_two_zero_counterexample` (`Papers/arxiv_2205_15932/DecoratedBinTree.lean`): on
    `\mu = (27/28) \delta_0 + (1/28) \delta_2`, `fptCoeff μ 2 0 = 27/392` whereas
    `2(\mu_2 + \mu_1^2) = 1/14`.
  - `Papers.arxiv_2205_15932.fptCoeff_two_one_counterexample` (`Papers/arxiv_2205_15932/DecoratedBinTree.lean`): on
    `\mu = (8/9) \delta_0 + (1/9) \delta_3`, `fptCoeff μ 2 1 = 16/81` whereas
    `2(\mu_3 + 2\mu_1\mu_2) = 2/9`.
- **Amended statements**:
  - `Papers.arxiv_2205_15932.fptCoeff_two_zero`:
    `fptCoeff μ 2 0 = 2 * (μ.real {2} * μ.real {0} + μ.real {1} ^ 2)`.
  - `Papers.arxiv_2205_15932.fptCoeff_two_one`:
    `fptCoeff μ 2 1 = 2 * (μ.real {3} * μ.real {0} + 2 * μ.real {1} * μ.real {2})`.

### 2. Swapped Exponents in Binary `0/k` Tree Weight Factorization (Section 5.3)

- **Source location**: `ParkingBinary.tex`, Section 5.3, Remark (Combinatorial counting, line 958).
- **Note**: For a zero-flux `0/k` fully parked tree of size `n` (with `k \mid n`), the
  total number of arriving cars is `n`, so `n/k` vertices carry `k` cars and `(1 - 1/k)n = n - n/k`
  vertices carry `0` cars. The printed formula swaps these exponents, writing
  `\mu_0^{n/k} \mu_k^{(1 - 1/k)n}` in place of `\mu_0^{(1 - 1/k)n} \mu_k^{n/k}`.
- **Counterexample**: `Papers.arxiv_2205_15932.weight_of_binary0k_counterexample` in
  `Papers/arxiv_2205_15932/DecoratedBinTree.lean` exhibits a size-`3` zero-flux `0/3` fully parked
  tree under `\mu = (8/9)\delta_0 + (1/9)\delta_3`, with true weight `64/729` vs. `8/729` for the
  printed formula.
- **Formalized statement**: `Papers.arxiv_2205_15932.weight_of_binary0k` proves
  `k ∣ n ∧ weight μ t = (μ.real {0}) ^ (n - n / k) * (μ.real {k}) ^ (n / k)`.

### 3. Omitted `1 / \sqrt{G(0)}` Factor in `\mathbf{F}'_0(x)` in the Proof of Lemma 3 (Section 4.2)

- **Source location**: `ParkingBinary.tex`, Section 4.2, proof of Lemma 3 (line 836).
- **Note**: Differentiating the parametric formula for `\mathbf{F}_0(x)` in Section 4.2 (`\mathbf{F}_0(x) = 2 G(Y) \sqrt{G(Y) - Y G'(Y)} / ((2 G(Y) - Y G'(Y)) \sqrt{G(0)})`) in the proof of Lemma 3 omits the constant factor `\sqrt{G(0)} = \sqrt{\mu_0}` in the denominator of the displayed formula for `\mathbf{F}'_0(x)` (and similarly in the prefactor of `\mathbf{F}''_0(x)` on line 839, which leaves the `+\infty` limit and Lemma 3 itself unaffected).
- **Counterexample**: `Papers.arxiv_2205_15932.deriv_fptBoldZero_counterexample` in
  `Papers/arxiv_2205_15932/KernelEnumeration.lean` evaluates `\mu = (4/9)\delta_0 + (5/9)\delta_2` at
  `x_c / 2`, where `\sqrt{\mu_0} = 2/3 \neq 1` and the printed formula differs from
  `deriv (fptBoldZero μ) x` by a factor of `3/2`.
- **Formalized statement**: `Papers.arxiv_2205_15932.hasDerivAt_fptBoldZero` includes
  `Real.sqrt (μ.real {0})` in the denominator.

### 4. Omitted Subcriticality Hypothesis in the Statement of Lemma 4 (Criticality, Section 5.2)

- **Source location**: `ParkingBinary.tex`, Section 5.2, Lemma 4 (Criticality, lines 880–881).
- **Note**: The statement of Lemma 4 reads *"Suppose (\star). Then we have equality in (1) iff for any \varepsilon > 0 the law with generating function G_\varepsilon(t) = G(t) + \varepsilon t - \varepsilon is supercritical."* The standing assumption that `\mu` is subcritical (used in the first sentence of the proof on line 883) is omitted from the statement: any strictly supercritical law satisfying `(\star)` also makes every `G_\varepsilon` supercritical without equality in Equation (1) (Theorem 1).
- **Counterexample**: `Papers.arxiv_2205_15932.criticality_lemma_supercritical_counterexample` in
  `Papers/arxiv_2205_15932/PhaseTransition.lean` uses `\mu = (1/2)\delta_0 + (1/2)\delta_2` (`\alpha = 1 > 1/14`), which satisfies `(\star)` and makes `perturbMeasure μ ε` supercritical for every `\varepsilon \in (0, 1/2]`, yet `(t_c - 2) G(t_c) \neq t_c (t_c - 1) G'(t_c)`.
- **Formalized statement**: `Papers.arxiv_2205_15932.criticality_iff_forall_perturbMeasure_isSupercritical` adds the explicit hypothesis `IsSubcritical μ` (with `\varepsilon \in (0, \mu(\{0\})]` so `G_\varepsilon` remains a probability generating function).

### 5. Misplaced Factor of `4` in the Remark on `p_\circ > 1/2` (Section 5.2)

- **Source location**: `ParkingBinary.tex`, Section 5.2, Remark on `p_\circ > 1/2` (line 919).
- **Note**: Substituting `G(t_c) \le t_c / 2` into `p_\circ = t_c^2 / (4 (t_c - 1) G(t_c))`
  yields `p_\circ \ge t_c / (2 (t_c - 1)) > 1/2`. The printed inequality writes
  `p_\circ \ge 2 t_c / (t_c - 1)`, which is strictly greater than `2` and exceeds `1` whenever `t_c > 1`.
- **Counterexample**: `Papers.arxiv_2205_15932.voidProb_printed_bound_counterexample` in
  `Papers/arxiv_2205_15932/PhaseTransition.lean` exhibits the critical binary `0/2` law
  `\mu = (27/28)\delta_0 + (1/28)\delta_2`, where `voidProb μ \le 1 < 2 t_c / (t_c - 1)`.
- **Formalized statement**: `Papers.arxiv_2205_15932.voidProb_ge_of_critical` proves
  `pgfVal μ tc ≤ tc / 2`, `tc / (2 * (tc - 1)) ≤ voidProb μ`, and `1 / 2 < voidProb μ`.

## Source & Attribution

- **Title**: *Parking on the infinite binary tree*
- **Author(s)**: David Aldous, Alice Contat, Nicolas Curien, Olivier Hénard
- **Preprint (Formalized Source)**: https://arxiv.org/abs/2205.15932 (`arXiv:2205.15932v2`, submitted May 31, 2022; compiled from `ParkingBinary.tex`)
- **Published Version**: *Probability Theory and Related Fields* (2023), DOI: https://doi.org/10.1007/s00440-023-01189-6
- **Copyright**: Copyright © 2022 (preprint) / 2023 (published version) David Aldous, Alice Contat, Nicolas Curien, Olivier Hénard (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled theorem, proposition, lemma, and analytic/probabilistic
remark in `ParkingBinary.tex` (up to `\end{document}`) is
formalized under standard Lean axioms inside `namespace Papers.arxiv_2205_15932`:

- **Section 1 & 2 (`ParkingProcess`, `PhaseTransition`, `RDEBounds`)**: lowest-cars-first
  parking on the infinite binary tree `𝔹 = List Bool`, the recursive distributional
  identity `X =^{(d)} (X_1 - 1)_+ + (X_2 - 1)_+ + A`, the subcritical/supercritical
  dichotomy, supercriticality when `E[A] > 1`, radius `≥ 2` of `X` in the subcritical
  regime, automatic finite mean `E[X] ≤ 2(1 - p_∘) ≤ 2` and balance identity
  `E[X] + E[A] = 2(1 - p_∘)` for arbitrary probability-measure solutions of the RDE,
  monotonicity under shifting mass from `0` to `1`, sharpness of the subcritical bounds
  `p_∘ > 1/2`, `E[X] + E[A] < 1`, and `E[F] + E[A] < 1/2`, and almost-sure finiteness
  of subcritical occupied clusters.
- **Section 3 (`DecoratedBinTree`, `TutteSeries`, `Decomposition`)**: decorated finite
  binary subtrees, fully parked trees `𝕋_n^{(p)}`, Tutte's coefficient recurrence,
  Catalan and `4^n` bounds, bivariate generating series `F(x, y)` and `𝐅(x, y)`, root
  cluster decomposition, fundamental fixed-point equations, uniqueness of positive roots,
  conditional zero-flux cluster-size series, and the `F`-characterization of
  subcriticality.
- **Section 4 (`KernelEnumeration`)**: Bousquet-Mélou–Jehanne kernel method, the
  critical-time condition `(⋆)`, divergence criteria for `(⋆)`, analytic inverse `Y(x)`
  with `Y'(x) → +∞`, parametric formula for `𝐅_0(x)`, and `𝐅_0''(x) → +∞` proving that
  the radius of convergence of `𝐅_0` is `x_c`.
- **Section 5 (`ExamplesModels`, `PhaseTransition`, `WhiteClusterIso`,
  `WhiteClusterLaw`, `WhiteClusters`)**: location of the phase transition under `(⋆)`,
  lower bound `t_c > 2`, perturbation characterization of criticality, critical formulas
  for `p_∘` and `p_•`, universal `p_∘ > 1/2` bound, supercriticality and survival
  probability of white void Bienaymé–Galton–Watson clusters, ordered Ulam–Harris tree
  isomorphism for root white clusters, exact finite-horizon/generation-size/finite-tree/
  infinite-ray Galton–Watson law equivalence, almost-sure existence of infinitely many
  pairwise disjoint infinite white void clusters simultaneously with finite black clusters,
  and complete phase classifications for binary `0/2`, binary `0/k`, Poisson, geometric,
  non-generic critical, and dense subcritical arrival laws.

Non-formalized material consists solely of heuristic scaling-limit conjectures (stable
growth-fragmentation trees and cluster-size `n^{-5/2}` / `n^{-7/3}` asymptotics in
Section 1 and Section 6.1) and open research discussions (Sections 6.2–6.3). Five minor
statement/formula discrepancies found in the compiled source are documented with
compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1 & Sec. 2.1–2.2 (Lemma 1, Proposition 1, Eq. (2)) | `Papers.arxiv_2205_15932.ParkingProcess` | `binTreeGraph`, `parkingMeasure`, `parkingVisits`, `IsSubcritical`, `IsSupercritical`, `dichotomy_subcritical_supercritical`, `expectedVisits_add_expectedArrival`, `no_infinite_black_cluster` |
| Sec. 3.1 (Fully parked trees, Tutte recurrence, Sec. 5.3 counting) | `Papers.arxiv_2205_15932.DecoratedBinTree` | `DecoratedBinTree`, `fptFinset`, `weight`, `fptCoeff`, `fptBoldCoeff`, `fptCoeff_tutte_recurrence`, `fptCoeff_two_zero`, `fptCoeff_two_one`, `weight_of_binary0k` |
| Sec. 3.1 & 4.1 (Tutte functional equation) | `Papers.arxiv_2205_15932.TutteSeries` | `pgfSeries`, `pgfVal`, `fptBoldZero`, `fptSeries`, `fptBoldSeries`, `fptFluxPowerSeries_tutte_eq`, `tutte_eq` |
| Sec. 3.2 (Proposition 2, Eqs. (5)–(8)) | `Papers.arxiv_2205_15932.Decomposition` | `rootClusterEvent`, `measureReal_rootClusterEvent`, `hasSum_fptCoeff_voidProb`, `mu0_mul_voidProb_mul_fptBoldZero_sq`, `isSubcritical_iff_exists_pos_fptBoldZero_eq` |
| Sec. 4.1–4.2 (Kernel method, Lemmas 2–3) | `Papers.arxiv_2205_15932.KernelEnumeration` | `lagrangePsi`, `HasCriticalTime`, `critRadius`, `kernelY`, `hasDerivAt_fptBoldZero`, `tendsto_iteratedDeriv_two_fptBoldZero_atTop`, `radius_fptBoldZeroSeries_eq_critRadius` |
| Sec. 1 & 5.3 (Non-generic & parametric examples) | `Papers.arxiv_2205_15932.ExamplesModels` | `binary0kMeasure`, `binary0kCritAlpha`, `hasCriticalTime_poissonMeasure`, `hasCriticalTime_geometricMeasure`, `nonGenericMeasure`, `denseSubcritMeasure` |
| Sec. 1 & 5.1–5.3 (Theorems 1–2, Lemma 4, Remark on `p_\circ > 1/2`) | `Papers.arxiv_2205_15932.PhaseTransition` | `isSubcritical_iff_threshold`, `criticality_iff_forall_perturbMeasure_isSupercritical`, `critical_computations`, `half_lt_voidProb_of_isSubcritical`, `whiteClusterOffspring`, `isSubcritical_binary0kMeasure_iff`, `isSubcritical_poissonMeasure_iff`, `isSubcritical_geometricMeanParam_iff` |
| Sec. 1 & 5.2 (Eq. (2), `p_\circ > 1/2` sharpness) | `Papers.arxiv_2205_15932.RDEBounds` | `integrable_and_integral_le_two_of_rde`, `not_two_lt_integral_of_rde`, `exists_subcritical_bounds_sharp` |
| Sec. 1 (white void clusters, ordered Ulam–Harris isomorphism) | `Papers.arxiv_2205_15932.WhiteClusterIso` | `whiteCluster`, `voidChildrenCount`, `whiteUlamRel`, `whiteTreeCfg`, `whiteClusterIso`, `infinite_whiteCluster_nil_iff` |
| Sec. 1 & 5 (`whiteTreeCfg` Galton–Watson law) | `Papers.arxiv_2205_15932.WhiteClusterLaw` | `measurableSet_isVoid`, `measurable_whiteTreeCfg`, `condWhiteLaw_ball_eq`, `condWhiteLaw_map_ulamHarrisGenSize`, `condWhiteLaw_real_ulamHarrisAliveSet_eq`, `condWhiteLaw_real_hasInfiniteUlamHarrisRay` |
| Sec. 1 & 5 (survival & infinitely many infinite white clusters) | `Papers.arxiv_2205_15932.WhiteClusters` | `measureReal_isVoid_and_infinite_whiteCluster`, `measureReal_isVoid_and_infinite_whiteCluster_pos`, `ae_infinite_disjoint_infinite_whiteClusters`, `ae_subcritical_no_black_and_infinite_whiteClusters` |

All modules are re-exported via `Papers.arxiv_2205_15932` (`Papers/arxiv_2205_15932.lean`).
