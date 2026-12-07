# Formalization of `arXiv:2211.07948`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ce Wang, *The uniform measure for
quantum walk on hypercube: A quantum Bernoulli noises approach*, Journal of Mathematical Physics
(2022), DOI `10.1063/5.0070451`, `arXiv:2211.07948v1` (`main.tex`).

## Source & Attribution

- **Title**: *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises approach*
- **Author(s)**: Ce Wang
- **Copyright**: Copyright © 2022 Ce Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07948 (`arXiv:2211.07948v1`); DOI: https://doi.org/10.1063/5.0070451; Journal of Mathematical Physics (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Architecture

### Shared Prerequisites (`PaperLib/`)

- `PaperLib.Probability.Malliavin.QuantumBernoulli.SampleSpace`:
  canonical discrete-time inhomogeneous Bernoulli sample space `ProbabilityTheory.BernoulliSampleSpace`
  ($\Omega = \{-1, 1\}^{\mathbb{N}}$), infinite product probability measure
  `ProbabilityTheory.bernoulliNoiseMeasure` ($\mathbb{P}_p$) with finite-marginal uniqueness
  (`ProbabilityTheory.existsUnique_bernoulliNoiseMeasure`), standardized Bernoulli functionals
  `ProbabilityTheory.bernoulliStdVar` ($Z_n$), mutual independence, moments, and two-point
  coordinate span.
- `PaperLib.Probability.Malliavin.QuantumBernoulli.ChaosBasis`:
  Walsh–Bernoulli chaos monomials `ProbabilityTheory.bernoulliChaosFun` and
  `ProbabilityTheory.bernoulliChaosLp`, orthonormality, chaotic representation theorem
  `ProbabilityTheory.span_bernoulliChaosLp_topologicalClosure`, canonical chaotic `HilbertBasis`
  `ProbabilityTheory.bernoulliChaosBasis` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`, separability,
  and infinite-dimensionality.
- `PaperLib.Probability.Malliavin.QuantumBernoulli.Operators`:
  bounded annihilation, creation, number, and spin-flip shift operators
  (`ProbabilityTheory.bernoulliAnnihil`, `ProbabilityTheory.bernoulliCreate`,
  `ProbabilityTheory.bernoulliNumber`, `ProbabilityTheory.bernoulliShift`), chaotic series
  expansions, mutual adjointness, unit norms, and the Malliavin finite-difference gradient formula.
- `PaperLib.Probability.Malliavin.QuantumBernoulli.Anticommutation`:
  different-time commutativity, equal-time canonical anti-commutation relations (CAR),
  equal-time non-commutativity sharpness, self-adjoint unitary shift involutions acting by symmetric
  difference on the chaos basis, and complementary orthogonal number projections.
- `PaperLib.Probability.Malliavin.QuantumBernoulli.FiniteHorizon`:
  $2^{n+1}$-dimensional finite-horizon position subspaces `ProbabilityTheory.bernoulliSubspace`,
  canonical finite orthonormal bases `ProbabilityTheory.bernoulliSubspaceBasis`, invariance and
  restricted equal-time CAR operators (`ProbabilityTheory.bernoulliSubspaceAnnihil`,
  `ProbabilityTheory.bernoulliSubspaceCreate`, `ProbabilityTheory.bernoulliSubspaceShift`),
  orthogonal projections `ProbabilityTheory.bernoulliProj`, and strong convergence to the identity.
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph`:
  binary uniform Hamming graph `SimpleGraph.uniformHammingGraph m 2` and hypercube graph
  `SimpleGraph.hypercubeGraph m` with regularity and edge-count theorems.

### Paper Modules (`Papers/arxiv-2211.07948/`, in `namespace Papers.arxiv_2211_07948`)

| Module | Source section (`main.tex`) | Mathematical scope |
|:--- |:--- |:--- |
| `Hypercube.lean` | Subsection 3.1 (lines 205–303) | Binary Hamming distance `hypercubeHammingDist`, power-set hypercube `powersetHypercubeGraph` (Def. 3.1), indicator graph isomorphisms `powersetHypercubeIsoUniform` and `powersetHypercubeIso` (Prop. 3.1), regularity, edge count, unique toggle adjacency (Prop. 3.2, Cor. 3.3), and `n = 1` setup (Eq. (3.29)). |
| `CoinSystem.lean` | Subsection 3.2 (lines 304–394) | Coin operator systems `isCoinOperatorSystem` (Def. 3.2), partition-of-unity & star-projection properties, resolution-of-identity characterization (Thm. 3.4), hypercube signs `hypercubeSign` ($\varepsilon_\tau$), weighted sums `weightedCoinSum` (Def. 3.3), unitarity (Prop. 3.5), unit-modulus eigenvalues, and `coordProjCoin` witness. |
| `WalkModel.lean` | Subsection 3.3 (lines 395–521) | Shift-adjacency characterization (`powersetHypercubeGraph_adj_iff_existsUnique_bernoulliShift`, `powersetHypercubeGraph_adj_iff_existsUnique_bernoulliSubspaceShift`, Thm. 3.6, Rem. 3.1), unitary walk evolution `quantumWalkEvolution` (Thm. 3.7, Eq. (3.12)), walk states `quantumWalkState`, vertex probabilities `walkPositionProb` (Def. 3.4), probability normalization, and `coordProjCoin` benchmarks. |
| `ProbabilityFormula.lean` | Subsection 3.4 part 1 (lines 523–754) | Dual Walsh–Hadamard vectors `dualChaosVec` (Eq. (3.15)), commuting shift products `vertexShiftProd` (Eq. (3.17)), subset expansion `vertexShiftProd_eq_sum` (Eq. (3.18)), vacuum generation (Prop. 3.8), shift absorption (Prop. 3.9, Eq. (3.19)), dual eigenbasis `dualChaosBasis` (Thm. 3.10), common fixed point `shiftFixedPoint` (Cor. 3.11), coin components `coinComponent` (Rem. 3.3), diagonalized evolution (Thm. 3.12), basis invariance, and closed-form probability formula `walkPositionProb_eq_norm_sq` (Thm. 3.13). |
| `LimitDistribution.lean` | Subsection 3.4 part 2 (lines 755–875) | Cesàro time-averaged distribution `walkPositionProbAvg` (Def. 3.5), off-diagonal equal-eigenvalue pairs `offDiagEqualEigPairs`, complex and real limit distribution theorems (Thm. 3.14), eigenstate construction `eigenInitialState` and existence on nontrivial finite-dimensional coin spaces (Rem. 3.4), and convergence to the uniform distribution under distinct eigenvalues (Thm. 3.15). |
| `StationaryMeasure.lean` | Subsection 3.5 (lines 877–977) | Probability measures `isHypercubeProbMeasure` and uniform measure `hypercubeUniformMeasure` on $\Gamma_n$ (bridged to Mathlib's `Measure.uniformOfFinset`, `uniformOn`, and `PMF`), stationary measures `isStationaryMeasure` & `producesUniformStationaryMeasure` (Def. 3.6), pure dual-chaos stationary theorem (Thm. 3.16), orthogonal-eigenvector stationary theorem (Thm. 3.17), and positive/negative witnesses. |
| `ExampleTwoDim.lean` | Subsection 3.6 (Eq. (3.29), Example 3.1, lines 979–1073) | Concrete 2D hypercube setup (`bernoulliSubspace_one_eq_span`, `hypercube_one_setup`) and Example 3.1: 2D off-diagonal coin system `examOneCoin` on `EuclideanSpace ℂ (Fin 2)`, exact spectra `{-1, 1}` / `{-I, I}`, distinct-eigenvalue uniform convergence theorem for arbitrary eigenvector families, and concrete eigenvector witness `examOneEigvec` for Thm. 3.15. |
| `ExampleFourDim.lean` | Subsection 3.6 (Example 3.2, Eq. (3.32), lines 1076–1172) | Example 3.2: 4D diagonal coin system `examTwoCoin` on `EuclideanSpace ℂ (Fin 4)`, explicit orthonormal eigenvectors `examTwoEigvec`, normalized state `examTwoInitState`, orthogonality of coin components, and uniform stationary measure witness for Thm. 3.17. |

## Source Correspondence Notes

- **Generalizations:** Subsection 3.2 (`CoinSystem.lean`) holds for arbitrary complex Hilbert spaces
  without separability or dimension lower bounds. Subsections 3.3–3.5 (`WalkModel.lean`,
  `ProbabilityFormula.lean`, `LimitDistribution.lean`, `StationaryMeasure.lean`) work for any
  finite-dimensional complex coin Hilbert space (indexed by any finite orthonormal basis
  `e : OrthonormalBasis ι ℂ K`) without requiring unused lower bounds $\dim \mathcal{K} \ge n + 1$
  or $\dim \mathcal{K} \ge 2^{n+1}$, and all position-probability and stationary-measure predicates
  are proved independent of the choice of orthonormal coin basis `e`.
- **Minor typographical slips in `main.tex`:**
  - Line 272 (proof of Proposition 3.1): upper limit `n-1` appears for `n` in the indicator sum.
  - Line 701 (proof of Theorem 3.12): $\widehat{Z}_{\sigma}$ appears once for
    $\widehat{Z}_{\tau}$, corrected on line 705.
  - Line 884 (Subsection 3.5): duplicated word `"that"`.
  - Line 1070 (Example 3.1): $\tau_1, \tau_1 \in \Gamma_1$ with $\tau_1 \neq \tau_2$
    is a slip for $\tau_1, \tau_2 \in \Gamma_1$.
