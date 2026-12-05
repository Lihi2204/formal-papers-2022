# Falconn++: A Locality-Sensitive Filtering Approach for Approximate Nearest Neighbor Search

Lean 4 formalization of Ninh Pham and Tao Liu, *Falconn++: A Locality-sensitive Filtering Approach
for Approximate Nearest Neighbor Search* (`arXiv:2206.01382v2`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Scope & Summary

This formalization establishes all sound mathematical definitions, lemmas, algebraic identities,
and algorithmic invariants in `arXiv:2206.01382`, while formally refuting two key theoretical
claims of the paper under all standing hypotheses (with concrete standing-hypothesis non-vacuity
witnesses):

- **Formalized and proved under standard Lean axioms**:
  - Unit-sphere Euclidean/inner-product NNS equivalence (Section 1).
  - Definition 1 (`def:LSH`, Section 2.1), wrapping `Cslib.Probability.IsLocalitySensitive` and
    `Cslib.DataStructure.NearNeighbor.MeasureLSH` (amplification, exponent $\rho$, query failure
    bound).
  - Cross-polytope LSH (`eq:FalconnDef`, Section 2.2) and an unconditional proof of **Lemma 1**
    (`eq:FalconnProb`, citing Andoni et al. [Falconn, Theorem 1]): the exact logarithmic collision
    exponent $1 / (4 / r^2 - 1)$ and Falconn's asymptotic LSH exponent
    $\rho = (4 / (c^2 r^2) - 1) / (4 / r^2 - 1)$.
  - Exact finite-$D$ orthogonal decomposition, extreme-order-statistic concentration of
    $\max_{i \in [D]} |\mathbf{q}^\top \mathbf{r}_i|$, and an unconditional proof of **Lemma 2**
    (`lm:CEOs`, `eq:CEOs`, Section 2.3 and Section 3.4 general inner product), including exact
    expectation order preservation.
  - Definition 2 (`def:LSF`, Section 3.1), abstract LSH + LSF composition, and exponent
    monotonicity criteria (including why uniform random discarding increases $\rho$).
  - **Theorem 1 (`thm:main`) under the unconditioned CEOs Gaussian model** of Appendix A (Mills'
    ratio upper bound, strict monotonicity of $\Delta\mu / \sigma$, close/far Gaussian bounds) and
    for **unconditioned** finite-$D$ CEOs filtering on $D$ i.i.d. standard Gaussian vectors.
  - Section 3.3 algebraic identities for the hypothetical independent-product exponent $\rho'$,
    scaling comparisons, and parameter relations.
  - Section 3.4 centering invariance, Algorithm 1 (`alg:FalconnMultiProbe`) bucket-count and
    multi-probe scaling invariants, top-$m$ projection filtering optimality, and Appendix B global
    threshold existence for theoretical LSF.
- **Refuted under all standing hypotheses (see `## Refuted Key Results` and
  `## Formalization Notes`)**:
  - Applying the threshold-$t$ filter of **Theorem 1** (`thm:main`, `main.tex:481-499`) *inside
    cross-polytope hash buckets* $h_D(\mathbf{q})$ as an LSF mechanism (`def:LSF`,
    `main.tex:445-452`).
  - The resulting **Section 3.3 Falconn++ asymptotic exponent reduction** $\rho' < \rho$
    (`main.tex:530-539`, Abstract `main.tex:223`, Introduction `main.tex:283`).

## Source & Attribution

- **Title**: *Falconn++: A Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search*
- **Author(s)**: Ninh Pham, Tao Liu
- **Copyright**: Copyright © 2022 Ninh Pham, Tao Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01382v2 (`arXiv:2206.01382v2`, NeurIPS 2022 camera-ready)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1 (`thm:main`, `main.tex:481-499`, `arXiv:2206.01382`) as a bucket-level LSF mechanism
  under Definition 2 (`def:LSF`, `main.tex:445-452`)**: disproved by
  `Papers.arxiv_2206_01382.falconnPlus_refutes_lsf_far_bound` and
  `Papers.arxiv_2206_01382.falconnPlus_refutes_isLSF_sphere` (via the deterministic bucket
  identity `Papers.arxiv_2206_01382.inner_eq_maxAbsInner_of_crossPolytopeHash_eq`, exact vacuity
  for $r \ge \sqrt{2}$ in `Papers.arxiv_2206_01382.falconnPlus_filter_vacuous_of_sqrt_two_le`
  and `Papers.arxiv_2206_01382.falconnPlus_condSurvival_eq_one_of_sqrt_two_le`, and general
  convergence to $1$ in `Papers.arxiv_2206_01382.tendsto_falconnPlus_condSurvival_one`, paired
  with standing-hypothesis non-vacuity witnesses
  `Papers.arxiv_2206_01382.exists_unit_vectors_at_distances`,
  `Papers.arxiv_2206_01382.nonvacuity_witness_sub_sqrt_two`, and
  `Papers.arxiv_2206_01382.nonvacuity_witness_ge_sqrt_two`).
- **Section 3.3 Falconn++ asymptotic LSH exponent reduction $\rho' < \rho$ (`main.tex:530-539`,
  Abstract `main.tex:223`, Introduction `main.tex:283`, `arXiv:2206.01382`)**: disproved by
  `Papers.arxiv_2206_01382.falconnPlus_not_tendsto_falconnPlusRho`,
  `Papers.arxiv_2206_01382.falconnPlus_true_rho_eq_falconnRho`, and
  `Papers.arxiv_2206_01382.falconnPlus_refutes_exponent_improvement` (via
  `Papers.arxiv_2206_01382.falconnPlus_survival_exponent`, showing that the joint
  hash-and-filter survival exponent matches unfiltered cross-polytope LSH and converges to
  `falconnRho c r` rather than `falconnPlusRho c r`).

Downstream results not formalized (depend on refuted `thm:main` bucket LSF and Section 3.3
$\rho' < \rho$): the claimed $\mathcal{O}(d n^{\rho'})$ query-time improvement of Falconn++ over
Falconn and over the $\rho_* \ge 1 / c^2 - o(1)$ data-independent LSH lower bound
(`main.tex:572-589`, Abstract `main.tex:223`, Introduction `main.tex:283`, Section 3.4 opening
`main.tex:602`).

## Formalization Notes

### Conditioning inside cross-polytope buckets (`thm:main` and Section 3.3, `arXiv:2206.01382`)

In Section 3.2 (`main.tex:481-499`), the paper considers points $\mathbf{x}, \mathbf{y}$ that have
already hashed into the query's cross-polytope bucket $h_D(\mathbf{q})$, and applies the
asymptotic Gaussian distribution from Lemma 2 (`lm:CEOs`) to $\mathbf{y}^\top h_D(\mathbf{q})$
with threshold $t = (1 - r^2 / 2)\sqrt{2 \ln D}$. In Section 3.3 (`main.tex:530-539`), the
resulting upper bound $q_2$ is then multiplied by the cross-polytope collision probability $p_2$ to
obtain the exponent $\rho' = \rho / (1 + (1 - 1 / c^2)^2) < \rho$.

However, Lemma 2 describes the *unconditional* distribution of $\mathbf{y}^\top h_D(\mathbf{q})$
over the random vectors $\mathbf{r}_1, \dots, \mathbf{r}_D$, without conditioning on the bucket
collision $h_D(\mathbf{y}) = h_D(\mathbf{q})$. By the cross-polytope hash definition
(`eq:FalconnDef`, `main.tex:370`), whenever $h_D(\mathbf{y}) = h_D(\mathbf{q})$ we have the exact
deterministic identity
$$\mathbf{y}^\top h_D(\mathbf{q}) = \mathbf{y}^\top h_D(\mathbf{y}) = \max_{i \in [D]} |\mathbf{y}^\top \mathbf{r}_i| \ge 0$$
(`Papers.arxiv_2206_01382.inner_eq_maxAbsInner_of_crossPolytopeHash_eq`). This has two
consequences:

1. **For $r \ge \sqrt{2}$** (including the orthogonal regime $r \approx \sqrt{2}$ emphasized in
   `main.tex:589`), the threshold $t = (1 - r^2 / 2)\sqrt{2 \ln D} \le 0$, so every point colliding
   with $\mathbf{q}$ passes the filter deterministically for every $D \ge 1$
   (`Papers.arxiv_2206_01382.falconnPlus_filter_vacuous_of_sqrt_two_le`,
   `Papers.arxiv_2206_01382.falconnPlus_condSurvival_eq_one_of_sqrt_two_le`).
2. **For all $0 < r < 2$, $c > 1$, $cr < 2$**, the event
   $\max_i |\mathbf{y}^\top \mathbf{r}_i| < (1 - r^2 / 2)\sqrt{2 \ln D}$ has super-polynomially
   small probability $\le \exp(-D^\delta)$ for $\delta = (1 - (1 - r^2 / 2)^2)/2 > 0$
   (`Papers.arxiv_2206_01382.eventually_measureReal_maxAbsInner_le_exp_neg_rpow`), whereas the
   cross-polytope collision probability $\Pr[h_D(\mathbf{y}) = h_D(\mathbf{q})] = D^{-1/(4/(c^2 r^2)-1) + o(1)}$
   is only polynomially small (`Papers.arxiv_2206_01382.crossPolytope_collision_lower_bound`).
   Consequently,
   $$\Pr[\mathbf{y}^\top h_D(\mathbf{q}) \ge t \mid h_D(\mathbf{y}) = h_D(\mathbf{q})] \to 1 \quad (D \to \infty)$$
   (`Papers.arxiv_2206_01382.tendsto_falconnPlus_condSurvival_one`), so the filter does not
   satisfy the far-point inequality $\le q_2 < 1/2$ of Definition 2 / Theorem 1
   (`Papers.arxiv_2206_01382.falconnPlus_refutes_lsf_far_bound`,
   `Papers.arxiv_2206_01382.falconnPlus_refutes_isLSF_sphere`), and the true joint survival
   exponent (`Papers.arxiv_2206_01382.falconnPlus_survival_exponent`) yields an asymptotic
   exponent for Falconn++ equal to Falconn's $\rho$ rather than $\rho'$
   (`Papers.arxiv_2206_01382.falconnPlus_true_rho_eq_falconnRho`,
   `Papers.arxiv_2206_01382.falconnPlus_refutes_exponent_improvement`,
   `Papers.arxiv_2206_01382.falconnPlus_not_tendsto_falconnPlusRho`).

The standing hypotheses ($0 < r$, $1 < c$, $c r < 2$, unit vectors $\mathbf{q}, \mathbf{x}, \mathbf{y}$
at distances $r$ and $cr$) are jointly inhabited in every finite-dimensional real inner product
space of dimension $\ge 2$ (`Papers.arxiv_2206_01382.exists_unit_vectors_at_distances`), with
concrete witnesses in `EuclideanSpace ℝ (Fin 2)` for both the sub-orthogonal regime
(`Papers.arxiv_2206_01382.nonvacuity_witness_sub_sqrt_two`) and the $r \ge \sqrt{2}$ regime
(`Papers.arxiv_2206_01382.nonvacuity_witness_ge_sqrt_two`).

At the same time, the formalization verifies what *is* mathematically sound in Sections 3.2–3.3 and
Appendix A:

- **Unconditioned CEOs Gaussian model (Appendix A, `main.tex:947-979`)**: Under the asymptotic
  Gaussian laws $X \sim \mathcal{N}(\mu_1, \sigma_1^2)$ and $Y \sim \mathcal{N}(\mu_2, \sigma_2^2)$
  of Lemma 2 (corresponding to filtering with an *independent* or *unconditioned* CEOs projection),
  both the close-point bound $\Pr[X \ge t] \ge 1/2$ and the far-point bound
  $\Pr[Y \ge t] \le q_2 < q_1$ hold (`theorem_one_close_gaussian`, `theorem_one_far_gaussian`,
  `eventually_falconnQ2_lt_falconnQ1`), as do the finite-$D$ unconditioned CEOs filter asymptotics
  (`ceos_unconditioned_close_eq`, `ceos_unconditioned_close_lt`,
  `ceos_unconditioned_far_upper_exponent`).
- **Algebraic identities of Section 3.3 (`main.tex:532-588`)**: Given hypothetical independent
  probabilities $p_1 q_1$ and $p_2 q_2$, the algebraic limit formula `falconnPlusRho c r` and its
  properties (`tendsto_lshExponent_falconnPlus_product`, `falconnPlusRho_lt_falconnRho`,
  `falconnPlusRho_param_identity`) hold unconditionally.

## Module Structure & Source Correspondence

| Module | Source section(s) (`main.tex`) | Key declarations (`Papers.arxiv_2206_01382.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (`232-235`), §2.1 (`def:LSH`, `299-316`), §2.2 (`eq:FalconnDef`, `370`), §3.1 (`def:LSF`, `445-477`) | `isMinOn_norm_sub_iff_isMaxOn_inner`, `IsLSH`, `lshExponent`, `IsLSH.and`, `IsLSH.query_failure_bound`, `crossPolytopeHash`, `crossPolytopeBucket`, `crossPolytopeMeasure`, `inner_eq_maxAbsInner_of_crossPolytopeHash_eq`, `IsLSF`, `IsLSF.combined_sensitive`, `lshExponent_mul_le`, `lshExponent_uniform_discard_gt`, `falconnThreshold`, `falconnGamma`, `falconnQ1`, `falconnQ2`, `falconnRho`, `falconnPlusRho` |
| `GaussianTail.lean` | Appendix A (`935-979`), §3.3 (`532-588`), Appendix B (`991-995`) | `measureReal_Ici_stdGaussian_le_mills`, `measureReal_Ioi_stdGaussian_ge_div_exp`, `strictMonoOn_deltaMuDivSigma`, `theorem_one_close_gaussian`, `theorem_one_far_gaussian`, `tendsto_lshExponent_falconnQ1_falconnQ2_zero`, `falconnRho_lt_inv_sq`, `falconnPlusRho_lt_falconnRho`, `tendsto_lshExponent_falconnPlus_product`, `falconnPlusRho_param_identity`, `existsUnique_theoreticalLSF_threshold` |
| `ExtremeOrderStats.lean` | §2.3 (`lm:CEOs`, `eq:CEOs`, `409-425`), §3.4 (`688-695`), unconditioned §3.2 (`481-499`) | `tendsto_measureReal_maxAbsInner_ge_sqrt_two_log`, `eventually_measureReal_maxAbsInner_le_exp_neg_rpow`, `tendsto_measureReal_abs_maxAbsInner_sub_sqrt_two_log`, `crossPolytopeMeasure_map_maxAbsInner_and_orth`, `ceos_expectation_eq`, `ceos_expectation_lt_iff`, `ceos_asymptotic_cdf`, `ceos_asymptotic_cdf_unit`, `ceos_unconditioned_close_eq`, `ceos_unconditioned_close_lt`, `ceos_unconditioned_far_upper_exponent` |
| `CrossPolytope.lean` | §2.2 (`eq:FalconnProb`, `376-384`), §3.2–3.3 refutations (`481-499`, `530-539`), non-vacuity | `crossPolytope_collisionProb_pos`, `crossPolytope_collision_upper_bound`, `crossPolytope_collision_lower_bound`, `crossPolytope_collision_exponent`, `falconn_asymptotic_rho`, `falconnPlus_filter_vacuous_of_sqrt_two_le`, `falconnPlus_condSurvival_eq_one_of_sqrt_two_le`, `tendsto_falconnPlus_condSurvival_one`, `falconnPlus_refutes_lsf_far_bound`, `falconnPlus_refutes_isLSF_sphere`, `falconnPlus_survival_exponent`, `falconnPlus_true_rho_eq_falconnRho`, `falconnPlus_refutes_exponent_improvement`, `falconnPlus_not_tendsto_falconnPlusRho`, `exists_unit_vectors_at_distances`, `nonvacuity_witness_sub_sqrt_two`, `nonvacuity_witness_ge_sqrt_two` |
| `Algorithm.lean` | §3.4 (`600-696`, `alg:FalconnMultiProbe`), Appendix B–C (`989`, `1014-1015`) | `argmax_inner_centered_iff`, `sum_centered_eq_zero`, `card_crossPolytopeBuckets`, `card_crossPolytopeBuckets_two`, `sum_card_bucketMembers_eq`, `avg_bucketSize_two_hashes`, `sum_scaled_bucketSize_eq`, `topKFilter`, `topKFilter_subset`, `length_topKFilter`, `topKFilter_ge_discarded`, `length_topKFilter_limitScaling` |

## Upstream Libraries Reused

- **Cslib / CslibFrontier**: `Cslib.Probability.IsLocalitySensitive`, `Cslib.Probability.andHash`,
  `Cslib.Probability.measureCollisionProb`, `Cslib.Probability.IsLocalitySensitive.measureAnd`,
  `Cslib.DataStructure.NearNeighbor.rho`, `Cslib.DataStructure.NearNeighbor.MeasureLSH`
  (`measureReal_query_numTables_eq_none_le`), `stdGaussian_map_inner`,
  `stdGaussian_map_inner_prod`, `gaussianReal_real_Iic_add_le`, `gaussianReal_zero_map_neg`.
- **TauCeti**: `TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf`,
  `TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf`,
  `TauCeti.Probability.cdf_gaussianReal_self`, `TauCeti.Probability.strictMono_cdf_gaussianReal`,
  `TauCeti.Probability.measureReal_gaussianReal_pos`,
  `TauCeti.Probability.measureReal_setOf_max_le_iid`, `Real.erfInv` / `Real.erf_erfInv`.
- **Mathlib**: `MeasureTheory`, `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.stdGaussian`, `Analysis.InnerProductSpace.PiL2`,
  `Analysis.SpecialFunctions.Pow.Asymptotics`, `Analysis.Calculus.Deriv`, `Order.Filter`.
